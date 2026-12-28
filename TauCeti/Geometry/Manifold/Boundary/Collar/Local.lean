/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Collar.Chart
public import TauCeti.Geometry.Manifold.Instances.HalfLine
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local collars of a manifold with boundary

`Boundary.Collar.Chart` reads a manifold with boundary in tangential and inward-normal
coordinates, and `Boundary.Collar.Manifold` proves those coordinates are a `C^k` atlas. What they
do not provide is a *collar*: the target of a collar chart is an arbitrary open subset of the
product model, so it does not exhibit any neighbourhood as a product. This file shrinks a collar
chart around a boundary point until its target is a genuine product box `V × [0, ε)`, and reads
off the resulting local product structure.

The shrinking is the elementary half of the collar-neighbourhood theorem: the boxes `V × [0, ε)`
are a neighbourhood basis of a point of the product model lying on the boundary factor, because
the sets `[0, ε)` are a neighbourhood basis of the origin of the one-dimensional half-space
model. The remaining, global half is to patch these boxes into a single neighbourhood of the whole
boundary, which is what Hirsch's bump-function argument does and what this file does not do.

## Main definitions

* `TauCeti.EuclideanHalfSpace.interiorEmbedding`: a homeomorphism of `ℝⁿ⁺¹` onto the open
  half-space, through which charts of a boundaryless manifold become interior half-space charts.
* `TauCeti.EuclideanHalfSpace.normalIio`: the initial segment `[0, ε)` of the one-dimensional
  half-space model, cut out by the normal coordinate, and
  `TauCeti.EuclideanHalfSpace.normalIioOpens`: the same segment as an open subspace.
* `TauCeti.IsProductCollarChart`: a collar chart whose target is a product box `V × [0, ε)`, is
  `C^k` in both directions, and cuts out the boundary as the zero slice of its normal coordinate.
* `TauCeti.EuclideanHalfSpace.homeomorphNormalIio`: that segment, read by its normal coordinate
  as the real interval `[0, ε)`.
* `TauCeti.EuclideanHalfSpace.normalIioOpensZero` and
  `TauCeti.EuclideanHalfSpace.homeomorphNormalIioOpens`: the origin of the open segment
  `normalIioOpens ε`, and that open segment read as the real interval `[0, ε)`.
* `TauCeti.IsProductCollarChart.homeomorphProd`: the local collar itself, a homeomorphism of the
  source of a product collar chart onto (its part of) the boundary times `[0, ε)`.
* `TauCeti.IsProductCollarChart.sourceOpens` and
  `TauCeti.IsProductCollarChart.sourceBoundaryOpens`: the source of a product collar chart and its
  boundary part, as open subspaces of the ambient manifold and of the canonical boundary manifold.
* `TauCeti.IsProductCollarChart.homeomorphProdOpens`: the local collar with all three of those
  factors read as open subspaces. This is the packaging the smooth local collar of
  `Boundary.Collar.Diffeomorph` is built on.

## Main results

* `TauCeti.EuclideanHalfSpace.exists_normalIio_subset`: the segments `[0, ε)` are a neighbourhood
  basis of the origin of the one-dimensional half-space model.
* `TauCeti.EuclideanHalfSpace.continuous_normalCoord_snd`: the depth is a continuous function on a
  cylinder `B × [0, ε)`.
* `TauCeti.EuclideanHalfSpace.setOf_normalCoord_lt_mem_nhds`: the points of depth less than `δ > 0`
  form a neighbourhood of the zero slice of a cylinder `B × [0, ε)`.
* `TauCeti.EuclideanHalfSpace.isCompact_setOf_normalCoord_le`: the part `[0, t]` of the open
  segment `[0, 1)` is compact for `t < 1`.
* `TauCeti.EuclideanHalfSpace.isLocalDiffeomorphAt_normalRay`: the normal ray is a local
  diffeomorphism at every positive parameter.
* `TauCeti.EuclideanHalfSpace.contMDiff_interiorEmbedding` and
  `TauCeti.EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm`: `interiorEmbedding` is smooth,
  and so is its inverse on the open half-space
  (`TauCeti.EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm_target`), so charts of a
  boundaryless manifold followed by it are smooth charts of interior points.
* `TauCeti.exists_isProductCollarChart_of_mem_boundary`: **every boundary point has a product
  collar chart.** This is the shrinking step.
* `TauCeti.IsProductCollarChart.image_source_inter_boundary`: a product collar chart carries the
  boundary onto the zero slice `V × {0}` of its box.
* `TauCeti.IsProductCollarChart.map_homeomorphProd_fst`: the first component of the local collar
  is the boundary retraction, in coordinates the map setting the normal coordinate to zero.
* `TauCeti.exists_homeomorph_prod_Ico_of_mem_boundary`: **a boundary point has a neighbourhood
  `U` homeomorphic to `(U ∩ ∂M) × [0, ε)`**, the local collar neighbourhood.

## Implementation notes

The height `ε` of the box is kept as a parameter rather than normalised to `1`. Rescaling the
normal coordinate is a diffeomorphism of the model half-space, so nothing is lost, and carrying
`ε` avoids inserting a rescaling into every chart produced here; the patching step chooses its own
heights anyway.

`TauCeti.IsProductCollarChart.homeomorphProd` is only a homeomorphism, not a diffeomorphism: its
target `(U ∩ ∂M) × [0, ε)` is a product of a piece of the boundary manifold of
`Boundary.Charts` with an interval, and identifying that manifold structure with the one the
chart transports is a separate step. What is smooth here is the chart itself, through
`IsProductCollarChart.contMDiffOn` and `IsProductCollarChart.contMDiffOn_symm`. That
identification is carried out downstream in `Boundary.Collar.Diffeomorph`, where
`TauCeti.IsProductCollarChart.diffeomorphProd` upgrades `homeomorphProdOpens` to a `C^k`
diffeomorphism.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Theorem 6.1 (the collar
  neighbourhood theorem, whose local half is proved here).
* J. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.25.
-/

public section

noncomputable section

open Function Set Topology WithLp

open scoped Manifold ContDiff

namespace TauCeti

namespace EuclideanHalfSpace

/-- The initial segment `[0, ε)` of the one-dimensional half-space model: the points whose normal
coordinate is smaller than `ε`. It is empty for `ε ≤ 0`, and is the model factor of the collar
boxes below. -/
def normalIio (ε : ℝ) : Set (EuclideanHalfSpace 1) := {t | t.val 0 < ε}

/-- Membership in the initial segment is one inequality on the normal coordinate. -/
@[simp]
theorem mem_normalIio {ε : ℝ} {t : EuclideanHalfSpace 1} : t ∈ normalIio ε ↔ t.val 0 < ε :=
    (Iff.rfl)

/-- The initial segments are open, being sublevel sets of the continuous normal coordinate. -/
theorem isOpen_normalIio (ε : ℝ) : IsOpen (normalIio ε) := by
  have : Continuous fun t : EuclideanHalfSpace 1 ↦ t.val 0 := by fun_prop
  exact isOpen_Iio.preimage this

/-- The initial segment `[0, ε)` of the one-dimensional half-space model as an open subspace. It
is empty for `ε ≤ 0`. -/
def normalIioOpens (ε : ℝ) : TopologicalSpace.Opens (EuclideanHalfSpace 1) :=
  ⟨normalIio ε, isOpen_normalIio ε⟩

/-- Membership in the open initial segment is one inequality on the normal coordinate. -/
@[simp]
theorem mem_normalIioOpens {ε : ℝ} {t : EuclideanHalfSpace 1} :
    t ∈ normalIioOpens ε ↔ t.val 0 < ε := mem_normalIio

/-- The normal coordinate of a point of the open initial segment `normalIioOpens ε` lies in
`[0, ε)`. -/
theorem val_zero_mem_Ico_of_mem_normalIioOpens {ε : ℝ} {t : EuclideanHalfSpace 1}
    (ht : t ∈ normalIioOpens ε) : t.val 0 ∈ Set.Ico (0 : ℝ) ε :=
  ⟨t.property, mem_normalIioOpens.1 ht⟩

/-- An initial segment of positive height contains the origin.

Not `@[simp]`: `mem_normalIio` and `val_zero_apply` already reduce this to `0 < ε`. -/
theorem zero_mem_normalIio {ε : ℝ} (hε : 0 < ε) : (0 : EuclideanHalfSpace 1) ∈ normalIio ε := by
  rw [mem_normalIio]
  simpa using hε

/-- An initial segment of positive height is nonempty. -/
theorem nonempty_normalIio {ε : ℝ} (hε : 0 < ε) : (normalIio ε).Nonempty :=
  ⟨0, zero_mem_normalIio hε⟩

/-- **The segments `[0, ε)` are a neighbourhood basis of the origin** of the one-dimensional
half-space model. This is the only point-set input to the shrinking step: it is what turns an
arbitrary neighbourhood of a boundary point into a product box. -/
theorem exists_normalIio_subset {W : Set (EuclideanHalfSpace 1)} (hW : IsOpen W)
    (h0 : (0 : EuclideanHalfSpace 1) ∈ W) : ∃ ε, 0 < ε ∧ normalIio ε ⊆ W := by
  have hpre : IsOpen (normalRay ⁻¹' W) := hW.preimage continuous_normalRay
  have h0' : (0 : ℝ) ∈ normalRay ⁻¹' W := by simpa using h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre 0 h0'
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hmem : t.val 0 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.property]
    exact ht
  have := hball hmem
  rwa [mem_preimage, normalRay_normalCoord] at this

/-- **The initial segment `[0, ε)` of the one-dimensional half-space model is the real interval
`[0, ε)`**, by the normal coordinate. It is the identification through which a local collar reads
as a product with a half-open interval. -/
def homeomorphNormalIio (ε : ℝ) : ↥(normalIio ε) ≃ₜ ↥(Set.Ico (0 : ℝ) ε) where
  toEquiv :=
    { toFun := fun t ↦ ⟨t.val.val 0, t.val.property, mem_normalIio.1 t.property⟩
      invFun := fun r ↦ ⟨normalRay r.val, by
        rw [mem_normalIio, normalRay_coe_apply_of_nonneg r.property.1]
        exact r.property.2⟩
      left_inv := fun t ↦ Subtype.ext (normalRay_normalCoord t.val)
      right_inv := fun r ↦ Subtype.ext (normalRay_coe_apply_of_nonneg r.property.1) }
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_normalRay.comp continuous_subtypeVal).subtype_mk _

/-- The interval identification is the normal coordinate. -/
@[simp]
theorem coe_homeomorphNormalIio {ε : ℝ} (t : ↥(normalIio ε)) :
    (homeomorphNormalIio ε t : ℝ) = t.val.val 0 := (rfl)

/-- The origin of the one-dimensional half-space model, as a point of the open initial segment
`normalIioOpens ε` of positive height. -/
def normalIioOpensZero {ε : ℝ} (hε : 0 < ε) : normalIioOpens ε :=
  ⟨0, zero_mem_normalIio hε⟩

/-- The origin of the open initial segment is the origin of the half-space model. -/
@[simp]
theorem coe_normalIioOpensZero {ε : ℝ} (hε : 0 < ε) :
    (normalIioOpensZero hε : EuclideanHalfSpace 1) = 0 := (rfl)

/-- Two points of the open initial segment with the same normal coordinate are equal. -/
theorem normalIioOpens_ext {ε : ℝ} {s t : normalIioOpens ε}
    (h : (s : EuclideanHalfSpace 1).val 0 = (t : EuclideanHalfSpace 1).val 0) : s = t :=
  Subtype.ext (by rw [← normalRay_normalCoord (s : EuclideanHalfSpace 1), h, normalRay_normalCoord])

/-- **Uniform depth inside an open set of normal parameters.** An open subset of the initial
segment `normalIioOpens ε` containing the origin contains every parameter of normal coordinate
below some positive `δ < ε`. -/
theorem exists_forall_mem_of_normalIioOpensZero_mem {ε : ℝ} (hε : 0 < ε)
    {O : Set (normalIioOpens ε)} (hO : IsOpen O) (h0 : normalIioOpensZero hε ∈ O) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ ∀ t : normalIioOpens ε, t.val.val 0 < δ → t ∈ O := by
  obtain ⟨δ, hδ, hδO⟩ := exists_normalIio_subset
    ((normalIioOpens ε).isOpen.isOpenMap_subtypeVal _ hO) ⟨_, h0, coe_normalIioOpensZero hε⟩
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε),
    fun t ht ↦ ?_⟩
  obtain ⟨t', ht', htt⟩ := hδO (mem_normalIio.2 (ht.trans_le (min_le_left _ _)))
  exact Subtype.ext htt ▸ ht'

/-- **Uniform depth inside an open subset of a cylinder.** For `B` compact, an open subset of
`B × [0, ε)` containing the zero slice contains every point of depth below some positive `δ < ε`. -/
theorem exists_forall_prod_mem_of_normalIioOpensZero_mem {B : Type*} [TopologicalSpace B]
    [CompactSpace B] {ε : ℝ} (hε : 0 < ε) {O : Set (B × normalIioOpens ε)} (hO : IsOpen O)
    (h0 : ∀ x, (x, normalIioOpensZero hε) ∈ O) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ ∀ p : B × normalIioOpens ε, p.2.val.val 0 < δ → p ∈ O := by
  obtain ⟨W, hWO, hW, h0W⟩ := eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (P := fun t x ↦ (x, t) ∈ O)
      fun x _ ↦ (hO.preimage continuous_swap).mem_nhds (h0 x))
  obtain ⟨δ, hδ, hδε, h⟩ := exists_forall_mem_of_normalIioOpensZero_mem hε hW h0W
  exact ⟨δ, hδ, hδε, fun p hp ↦ hWO _ (h p.2 hp) p.1 (mem_univ _)⟩

/-- The depth is a continuous function on the cylinder `B × [0, ε)`. -/
theorem continuous_normalCoord_snd {B : Type*} [TopologicalSpace B] {ε : ℝ} :
    Continuous fun p : B × normalIioOpens ε ↦ (p.2 : EuclideanHalfSpace 1).val 0 :=
  (contMDiff_val_zero (k := 0)).continuous.comp (continuous_subtypeVal.comp continuous_snd)

/-- The points of the cylinder `B × [0, ε)` of depth less than `δ > 0` form a neighbourhood of every
point of the zero slice. -/
theorem setOf_normalCoord_lt_mem_nhds {B : Type*} [TopologicalSpace B] {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (x : B) :
    {p : B × normalIioOpens ε | (p.2 : EuclideanHalfSpace 1).val 0 < δ} ∈
      𝓝 (x, normalIioOpensZero hε) :=
  (((isOpen_normalIio δ).preimage continuous_subtypeVal).preimage continuous_snd).mem_nhds
    (zero_mem_normalIio hδ)

/-- The open initial segment `normalIioOpens ε`, read by its normal coordinate as the real
interval `[0, ε)`. Its underlying set is `normalIio ε`, so this is `homeomorphNormalIio ε` with
its source read as the open subspace. -/
def homeomorphNormalIioOpens (ε : ℝ) : normalIioOpens ε ≃ₜ Ico (0 : ℝ) ε :=
  homeomorphNormalIio ε

/-- The interval reading of the open initial segment is the normal coordinate. -/
@[simp]
theorem coe_homeomorphNormalIioOpens {ε : ℝ} (t : normalIioOpens ε) :
    (homeomorphNormalIioOpens ε t : ℝ) = (t : EuclideanHalfSpace 1).val 0 := (rfl)

/-- The inverse of the interval reading of the open initial segment is the normal ray. -/
@[simp]
theorem coe_homeomorphNormalIioOpens_symm {ε : ℝ} (r : Ico (0 : ℝ) ε) :
    ((homeomorphNormalIioOpens ε).symm r : EuclideanHalfSpace 1) = normalRay r := (rfl)

/-- The normal coordinate of the zero point of an initial segment is zero. -/
@[simp↓] theorem val_zero_normalIioOpensZero {ε : ℝ} (hε : 0 < ε) :
    (normalIioOpensZero hε : EuclideanHalfSpace 1).val 0 = 0 := by
  rw [coe_normalIioOpensZero, val_zero_apply]

/-- Reading depth after constructing a point of the initial segment returns the given depth. -/
@[simp↓] theorem val_zero_homeomorphNormalIioOpens_symm {ε : ℝ} (t : Ico (0 : ℝ) ε) :
    (((homeomorphNormalIioOpens ε).symm t : EuclideanHalfSpace 1).val 0) = (t : ℝ) := by
  rw [coe_homeomorphNormalIioOpens_symm, normalRay_coe_apply_of_nonneg t.property.1]

/-- A real reparametrization that is `C^k` on the source normal interval and takes values in the
target interval gives a `C^k` map of the initial segments. The depth is read using `.val 0`. -/
theorem contMDiff_homeomorphNormalIioOpens_symm_of_contDiffOn
    {ε δ : ℝ} {k : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : MapsTo f (Ico 0 ε) (Ico 0 δ))
    (hsmooth : ContDiffOn ℝ k f (Ico 0 ε)) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) k (fun s : normalIioOpens ε ↦
      (homeomorphNormalIioOpens δ).symm
        ⟨f ((s : EuclideanHalfSpace 1).val 0),
          hf (val_zero_mem_Ico_of_mem_normalIioOpens s.property)⟩) := by
  apply (ContMDiff.subtypeVal_comp_iff (normalIioOpens δ) _).1
  simp only [Function.comp_def, coe_homeomorphNormalIioOpens_symm]
  exact ContMDiff.normalRay
    (hsmooth.contMDiffOn.comp_contMDiff (contMDiff_val_zero.comp contMDiff_subtypeVal)
      fun s ↦ val_zero_mem_Ico_of_mem_normalIioOpens s.property)
    (fun s ↦ (hf (val_zero_mem_Ico_of_mem_normalIioOpens s.property)).1)

/-- The interval reading sends the origin of the open initial segment to the origin of `[0, ε)`. -/
@[simp]
theorem homeomorphNormalIioOpens_normalIioOpensZero {ε : ℝ} (hε : 0 < ε) :
    homeomorphNormalIioOpens ε (normalIioOpensZero hε) = ⟨0, left_mem_Ico.2 hε⟩ :=
  Subtype.ext (by simp)

/-- The origin of `[0, ε)` corresponds to the origin of the open initial segment. -/
@[simp]
theorem homeomorphNormalIioOpens_symm_zero {ε : ℝ} (h : (0 : ℝ) ∈ Ico (0 : ℝ) ε) :
    (homeomorphNormalIioOpens ε).symm ⟨0, h⟩ = normalIioOpensZero (left_mem_Ico.1 h) :=
  (homeomorphNormalIioOpens ε).symm_apply_eq.2 (homeomorphNormalIioOpens_normalIioOpensZero _).symm

/-- The origin of the unit interval `[0, 1)` corresponds to the origin of the open initial
segment. This is the form `homeomorphNormalIioOpens_symm_zero` takes at height `1`, where
`Set.Ico.mk_zero` rewrites the origin of `[0, 1)` to `0`. -/
@[simp]
theorem homeomorphNormalIioOpens_one_symm_zero :
    (homeomorphNormalIioOpens 1).symm 0 = normalIioOpensZero one_pos :=
  homeomorphNormalIioOpens_symm_zero _

/-- The open initial segment `[0, ε)` of the one-dimensional half-space model is preconnected,
being homeomorphic to the real interval `[0, ε)`. -/
instance (ε : ℝ) : PreconnectedSpace (normalIioOpens ε) :=
  have := Subtype.preconnectedSpace (isPreconnected_Ico (a := (0 : ℝ)) (b := ε))
  (homeomorphNormalIioOpens ε).symm.surjective.denseRange.preconnectedSpace
    (homeomorphNormalIioOpens ε).symm.continuous

/-- The part `[0, t]` of the depth parameter `[0, 1)` is compact for `t < 1`. -/
theorem isCompact_setOf_normalCoord_le {t : ℝ} (ht : t < 1) :
    IsCompact {s : normalIioOpens 1 | (s : EuclideanHalfSpace 1).val 0 ≤ t} := by
  have hI : IsCompact (((↑) : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Icc 0 t) :=
    IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun s hs ↦
      ⟨⟨s, hs.1, hs.2.trans_lt ht⟩, rfl⟩
  convert (homeomorphNormalIioOpens 1).isCompact_preimage.2 hI using 1
  ext s
  simp [(s : EuclideanHalfSpace 1).property]

/-- The open embedding `t ↦ eᵗ` of the real line onto the open part `(0, ∞)` of the
one-dimensional half-space. -/
private def expRay (t : ℝ) : EuclideanHalfSpace 1 := normalRay (Real.exp t)

private theorem expRay_coe_apply (t : ℝ) : (expRay t).val 0 = Real.exp t := by
  simp [expRay, (Real.exp_pos t).le]

private theorem range_expRay : range expRay = {s | 0 < s.val 0} := by
  ext s
  refine ⟨?_, fun hs => ⟨Real.log (s.val 0), ?_⟩⟩
  · rintro ⟨t, rfl⟩
    simpa [expRay_coe_apply] using Real.exp_pos t
  · rw [expRay, Real.exp_log hs, normalRay_normalCoord]

private theorem isOpenEmbedding_expRay : IsOpenEmbedding expRay := by
  have hcoord : Continuous fun s : EuclideanHalfSpace 1 => s.val 0 := by fun_prop
  have hcomp : (fun s : EuclideanHalfSpace 1 => s.val 0) ∘ expRay = Real.exp :=
    funext expRay_coe_apply
  refine ⟨IsEmbedding.of_comp (continuous_normalRay.comp Real.continuous_exp) hcoord
    (hcomp ▸ Real.isOpenEmbedding_exp.isEmbedding), ?_⟩
  rw [range_expRay]
  exact isOpen_lt continuous_const hcoord

/-- A homeomorphism of `ℝⁿ⁺¹` onto the open half-space `{x | 0 < x 0}`, exponentiating the zeroth
coordinate and keeping the others. Composing the charts of a boundaryless manifold with it gives
charts in the half-space model whose points are all interior points. -/
def interiorEmbedding (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanHalfSpace (n + 1) :=
  collarDiffeomorph (k := ⊤) n
    (Prod.map id expRay ((euclideanHalfSpaceBoundaryNormalEquiv n).symm v))

/-- The zeroth coordinate of `interiorEmbedding` is the exponential of the zeroth coordinate. -/
@[simp]
theorem interiorEmbedding_coe_apply_zero (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (interiorEmbedding n v).val 0 = Real.exp (v 0) := by
  rw [interiorEmbedding, collarDiffeomorph_apply_zero, Prod.map_snd, expRay_coe_apply,
    euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd]

/-- The other coordinates of `interiorEmbedding` are unchanged. -/
@[simp]
theorem interiorEmbedding_coe_apply_succ (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin n) : (interiorEmbedding n v).val i.succ = v i.succ := by
  rw [interiorEmbedding, collarDiffeomorph_apply_succ, Prod.map_fst, id_eq,
    euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_fst, euclideanHalfSpaceBoundaryProj_apply]

/-- `interiorEmbedding` is an open embedding, with image the open half-space
(`TauCeti.EuclideanHalfSpace.range_interiorEmbedding`). -/
theorem isOpenEmbedding_interiorEmbedding (n : ℕ) :
    IsOpenEmbedding (interiorEmbedding n) :=
  (collarDiffeomorph (k := ⊤) n).toHomeomorph.isOpenEmbedding.comp <|
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_expRay).comp
      (euclideanHalfSpaceBoundaryNormalEquiv n).symm.toHomeomorph.isOpenEmbedding

/-- The image of `interiorEmbedding` is the open half-space, the interior of the model. -/
theorem range_interiorEmbedding (n : ℕ) :
    range (interiorEmbedding n) = {y | 0 < y.val 0} := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨v, rfl⟩
    rw [mem_ofPred_eq, interiorEmbedding_coe_apply_zero]
    exact Real.exp_pos _
  · refine ⟨euclideanHalfSpaceBoundaryNormalEquiv n
      (((collarDiffeomorph (k := ⊤) n).symm y).1, Real.log (y.val 0)), ?_⟩
    rw [interiorEmbedding, ContinuousLinearEquiv.symm_apply_apply, Prod.map_apply, id_eq]
    conv_rhs => rw [← (collarDiffeomorph (k := ⊤) n).apply_symm_apply y]
    refine congrArg _ (Prod.ext rfl ?_)
    rw [expRay, Real.exp_log hy, ← collarDiffeomorph_symm_apply_snd_apply_zero (k := ⊤),
      normalRay_normalCoord]

/-- Near a positive parameter, the normal ray read in charts is the identification of `ℝ` with
`EuclideanSpace ℝ (Fin 1)`. -/
private theorem writtenInExtChartAt_normalRay_eventuallyEq {r : ℝ} (hr : 0 < r) :
    writtenInExtChartAt 𝓘(ℝ) (𝓡∂ 1) r normalRay =ᶠ[𝓝 r]
      (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm := by
  filter_upwards [Ioi_mem_nhds hr] with u hu
  have : (normalRay u).val = (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm u := by
    ext i
    rw [Subsingleton.elim i 0]
    simp [max_eq_left hu.le]
  simpa [writtenInExtChartAt] using this

/-- At a positive parameter `r`, the normal ray is a local diffeomorphism from `ℝ` to the
half-line: near `r` it is the identification of `ℝ` with `EuclideanSpace ℝ (Fin 1)`, read in the
half-line. -/
theorem isLocalDiffeomorphAt_normalRay {k : WithTop ℕ∞} {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) k normalRay r := by
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm
  refine isLocalDiffeomorphAt_of_writtenInExtChartAt BoundarylessManifold.isInteriorPoint ?_
    continuous_normalRay.continuousAt ?_
  · rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
    simpa using hr
  · exact (isLocalDiffeomorphAt_of_eqOn (Φ := L.toPartialDiffeomorph) (by simp)
      fun _ _ ↦ by rw [L.coe_toPartialDiffeomorph]).congr_of_eventuallyEq
        (writtenInExtChartAt_normalRay_eventuallyEq hr)

/-- The derivative of the normal ray at a positive parameter is the identification of `ℝ` with
`EuclideanSpace ℝ (Fin 1)`. -/
theorem mfderiv_normalRay {r : ℝ} (hr : 0 < r) :
    mfderiv 𝓘(ℝ) (𝓡∂ 1) normalRay r =
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  refine HasMFDerivAt.mfderiv ⟨continuous_normalRay.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, hasFDerivWithinAt_univ]
  exact ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)
    ).hasFDerivAt.congr_of_eventuallyEq (writtenInExtChartAt_normalRay_eventuallyEq hr)

/-- `interiorEmbedding` is `C^k`, from `ℝⁿ⁺¹` to the half-space with its model with corners. -/
theorem contMDiff_interiorEmbedding (n : ℕ) {k : WithTop ℕ∞} :
    ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 1)) k (interiorEmbedding n) := by
  have hval : ContDiff ℝ k fun v ↦ (interiorEmbedding n v).val := by
    refine contDiff_piLp' 2 fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [interiorEmbedding_coe_apply_zero]
      exact Real.contDiff_exp.comp (contDiff_piLp_apply 2)
    · simp only [interiorEmbedding_coe_apply_succ]
      exact contDiff_piLp_apply 2
  exact ((𝓡∂ (n + 1)).contMDiffOn_symm.comp_contMDiff hval.contMDiff
    fun v ↦ ⟨interiorEmbedding n v, rfl⟩).congr fun v ↦ ((𝓡∂ (n + 1)).left_inv _).symm

/-- The inverse of `interiorEmbedding` is `C^k` on the open half-space, its image. -/
theorem contMDiffOn_interiorEmbedding_symm (n : ℕ) {k : WithTop ℕ∞} :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      ((isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph (interiorEmbedding n)).symm
      {y | 0 < y.val 0} := by
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun v ↦ WithLp.toLp 2 (Fin.cons (Real.log (v 0)) fun j : Fin n ↦ v j.succ)
  have hg : ContDiffOn ℝ k g {v | 0 < v 0} := by
    refine contDiffOn_piLp' 2 fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [g, Fin.cons_zero]
      exact Real.contDiffOn_log.comp (contDiffOn_piLp_apply 2) fun v (hv : 0 < v 0) ↦ hv.ne'
    · simp only [g, Fin.cons_succ]
      exact contDiffOn_piLp_apply 2
  have hie (y : EuclideanHalfSpace (n + 1)) (hy : 0 < y.val 0) :
      interiorEmbedding n (g y.val) = y := by
    refine EuclideanHalfSpace.ext _ _ (PiLp.ext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i)
    · simp [g, Real.exp_log hy]
    · simp [g]
  refine ((hg.contMDiffOn.comp (𝓡∂ (n + 1)).contMDiff.contMDiffOn fun y hy ↦ hy).congr
    fun y hy ↦ ?_)
  conv_lhs => rw [← hie y hy]
  exact (isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph_left_inv

/-- The inverse of `interiorEmbedding` is `C^k` on the target of `interiorEmbedding` viewed as an
open partial homeomorphism, which is the open half-space. -/
theorem contMDiffOn_interiorEmbedding_symm_target (n : ℕ) {k : WithTop ℕ∞} :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      ((isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph (interiorEmbedding n)).symm
      ((isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
        (interiorEmbedding n)).target := by
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target, range_interiorEmbedding]
  exact contMDiffOn_interiorEmbedding_symm n

/-- The normal coordinate `t ↦ t` of `[0, ε)` has injective differential. -/
theorem mvfderiv_val_zero_normalIioOpens_injective {ε : ℝ} (t : normalIioOpens ε) :
    Injective
      (mvfderiv (𝓡∂ 1) (fun s : normalIioOpens ε ↦ (s : EuclideanHalfSpace 1).val 0) t) := by
  -- The coordinate of `ℝ¹` is a linear isomorphism onto `ℝ`.
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hL : Injective L := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).injective
  have hval := (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 1) (n := 1)
    (U := normalIioOpens ε) t)
  have hfun : (fun s : normalIioOpens ε ↦ (s : EuclideanHalfSpace 1).val 0) =
      (L ∘ (𝓡∂ 1)) ∘ Subtype.val := by
    funext s
    simp [L, modelWithCornersEuclideanHalfSpace_apply, PiLp.equivOfUnique_apply]
  rw [hfun, mvfderiv_comp t ((L.contMDiff.comp (𝓡∂ 1).contMDiff).mdifferentiableAt one_ne_zero)
    (hval.mdifferentiableAt one_ne_zero)]
  intro v w h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    L.mvfderiv_comp_modelWithCorners_apply, L.mvfderiv_comp_modelWithCorners_apply] at h
  exact (hval.isInvertible_mfderiv one_ne_zero).injective (hL h)

end EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- A **product collar chart** on a manifold with boundary: a `C^k` chart in tangential and
inward-normal coordinates whose target is a box `V × [0, ε)`, and in which the boundary is the
zero slice of the normal coordinate.

Unlike `TauCeti.collarChart`, whose target is whatever open set the ambient chart happens to have,
the target here is a product, so the source is a product neighbourhood: that is what makes such a
chart a *local collar*, `TauCeti.IsProductCollarChart.homeomorphProd`.

The regularity `k` is an argument rather than a field of the chart, so that one chart can be a
product collar chart at several regularities. -/
structure IsProductCollarChart (k : WithTop ℕ∞)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1))
    (V : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Prop where
  /-- The collar has positive height. -/
  height_pos : 0 < ε
  /-- The chart is onto the product box `V × [0, ε)`. -/
  target_eq : φ.target = V ×ˢ EuclideanHalfSpace.normalIio ε
  /-- The chart is `C^k`. -/
  contMDiffOn : ContMDiffOn (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k φ φ.source
  /-- The inverse of the chart is `C^k`. -/
  contMDiffOn_symm : ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k φ.symm φ.target
  /-- The boundary is the zero slice of the normal coordinate. -/
  mem_boundary_iff : ∀ y ∈ φ.source, y ∈ (𝓡∂ (n + 1)).boundary M ↔ (φ y).2.val 0 = 0

namespace IsProductCollarChart

variable {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1)}
  {V : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}

/-- The source of a product collar chart, regarded as an open submanifold of the ambient
manifold. -/
def sourceOpens (_h : IsProductCollarChart k φ V ε) : TopologicalSpace.Opens M :=
  ⟨φ.source, φ.open_source⟩

/-- Membership in the open source of a product collar chart is membership in the chart source. -/
@[simp]
theorem mem_sourceOpens (h : IsProductCollarChart k φ V ε) {x : M} :
    x ∈ h.sourceOpens ↔ x ∈ φ.source := (Iff.rfl)

/-- The part of the boundary in the source of a product collar chart, regarded as an open
submanifold of the canonical boundary manifold. -/
def sourceBoundaryOpens (h : IsProductCollarChart k φ V ε) :
    TopologicalSpace.Opens ↥((𝓡∂ (n + 1)).boundary M) :=
  TopologicalSpace.Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ h.sourceOpens

/-- A boundary point belongs to the boundary part of the chart source exactly when its ambient
point belongs to the chart source. -/
@[simp]
theorem mem_sourceBoundaryOpens (h : IsProductCollarChart k φ V ε)
    {x : ↥((𝓡∂ (n + 1)).boundary M)} :
    x ∈ h.sourceBoundaryOpens ↔ (x : M) ∈ φ.source := (Iff.rfl)

/-- The tangential coordinate of a point in the source of a product collar chart lies in its
base. -/
theorem fst_mem_base (h : IsProductCollarChart k φ V ε) {y : M} (hy : y ∈ φ.source) :
    (φ y).1 ∈ V :=
  (h.target_eq ▸ φ.map_source hy).1

/-- Replacing the normal coordinate of a point in a product collar chart by another coordinate
in its normal interval stays in the chart target. -/
theorem mk_mem_target (h : IsProductCollarChart k φ V ε) {y : M} (hy : y ∈ φ.source)
    {t : EuclideanHalfSpace 1} (ht : t ∈ EuclideanHalfSpace.normalIio ε) :
    ((φ y).1, t) ∈ φ.target := by
  rw [h.target_eq]
  exact ⟨h.fst_mem_base hy, ht⟩

/-- Setting the normal coordinate of a point in a product collar chart to zero stays in the chart
target. -/
theorem fst_zero_mem_target (h : IsProductCollarChart k φ V ε) {y : M} (hy : y ∈ φ.source) :
    ((φ y).1, (0 : EuclideanHalfSpace 1)) ∈ φ.target :=
  h.mk_mem_target hy (EuclideanHalfSpace.zero_mem_normalIio h.height_pos)

/-- The base of a product collar chart is open: it is a factor of the open target. -/
theorem isOpen_base (h : IsProductCollarChart k φ V ε) : IsOpen V := by
  have hopen : IsOpen (V ×ˢ EuclideanHalfSpace.normalIio ε) := h.target_eq ▸ φ.open_target
  rcases isOpen_prod_iff'.1 hopen with ⟨hV, -⟩ | hV | hW
  · exact hV
  · rw [hV]
    exact isOpen_empty
  · exact absurd (EuclideanHalfSpace.nonempty_normalIio h.height_pos) (by rw [hW]; simp)

/-- **A product collar chart carries the boundary onto the zero slice of its box.** -/
theorem image_source_inter_boundary (h : IsProductCollarChart k φ V ε) :
    φ '' (φ.source ∩ (𝓡∂ (n + 1)).boundary M) = V ×ˢ ({0} : Set (EuclideanHalfSpace 1)) := by
  ext p
  constructor
  · rintro ⟨y, ⟨hy, hyb⟩, rfl⟩
    have hmem : φ y ∈ V ×ˢ EuclideanHalfSpace.normalIio ε :=
      h.target_eq ▸ φ.map_source hy
    exact ⟨hmem.1, EuclideanHalfSpace.eq_zero_iff.2 ((h.mem_boundary_iff y hy).1 hyb)⟩
  · rintro ⟨hp1, hp2⟩
    rw [Set.mem_singleton_iff] at hp2
    have hp : p ∈ φ.target := by
      rw [h.target_eq]
      refine ⟨hp1, ?_⟩
      rw [hp2]
      exact EuclideanHalfSpace.zero_mem_normalIio h.height_pos
    refine ⟨φ.symm p, ⟨φ.map_target hp, ?_⟩, φ.right_inv hp⟩
    rw [h.mem_boundary_iff _ (φ.map_target hp), φ.right_inv hp, hp2]
    exact EuclideanHalfSpace.val_zero_apply

/-- The boundary points of the source of a product collar chart, as a subtype, are homeomorphic
to its base. -/
def homeomorphBase (h : IsProductCollarChart k φ V ε) :
    ↥(φ.source ∩ (𝓡∂ (n + 1)).boundary M) ≃ₜ ↥V :=
  (φ.homeomorphOfImageSubsetSource inter_subset_left h.image_source_inter_boundary).trans
    ((Homeomorph.Set.prod V ({0} : Set (EuclideanHalfSpace 1))).trans (Homeomorph.prodUnique _ _))

/-- The identification of the boundary part with the base is the tangential coordinate.

Proved by `rfl` for want of a usable evaluation lemma for `Homeomorph.Set.prod`: the
`@[simps]`-generated `Homeomorph.Set.prod_apply` is stated for the subtype
`{p // p.1 ∈ V ∧ p.2 ∈ {0}}`, which does not unify with the `↥(V ×ˢ {0})` occurring here, so
neither `simp` nor `rw` can fire it and the composite has to be evaluated definitionally. -/
@[simp]
theorem coe_homeomorphBase (h : IsProductCollarChart k φ V ε)
    (y : ↥(φ.source ∩ (𝓡∂ (n + 1)).boundary M)) : (h.homeomorphBase y : _) = (φ y).1 := (rfl)

/-- **The local collar.** A product collar chart splits its source as the product of its part of
the boundary with the interval `[0, ε)`. -/
def homeomorphProd (h : IsProductCollarChart k φ V ε) :
    ↥φ.source ≃ₜ ↥(φ.source ∩ (𝓡∂ (n + 1)).boundary M) × ↥(EuclideanHalfSpace.normalIio ε) :=
  ((φ.toHomeomorphSourceTarget.trans (Homeomorph.setCongr h.target_eq)).trans
      (Homeomorph.Set.prod V (EuclideanHalfSpace.normalIio ε))).trans
    (h.homeomorphBase.symm.prodCongr (Homeomorph.refl _))

private def sourceInterHomeomorphSourceBoundaryOpens (h : IsProductCollarChart k φ V ε) :
    ↥(φ.source ∩ (𝓡∂ (n + 1)).boundary M) ≃ₜ h.sourceBoundaryOpens where
  toFun x := ⟨⟨x, x.property.2⟩, h.mem_sourceBoundaryOpens.2 x.property.1⟩
  invFun x := ⟨x.val.val, h.mem_sourceBoundaryOpens.1 x.property, x.val.property⟩
  left_inv x := Subtype.ext (rfl)
  right_inv x := Subtype.ext (Subtype.ext (rfl))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The local collar with its source, boundary part, and normal interval packaged as open
subspaces. Its underlying map is `homeomorphProd`; only the subtype packaging changes. -/
def homeomorphProdOpens (h : IsProductCollarChart k φ V ε) :
    h.sourceOpens ≃ₜ h.sourceBoundaryOpens × EuclideanHalfSpace.normalIioOpens ε :=
  h.homeomorphProd.trans <|
    h.sourceInterHomeomorphSourceBoundaryOpens.prodCongr (Homeomorph.refl _)

/-- The boundary component of the open-subspace local collar agrees with that of
`homeomorphProd`. -/
theorem coe_homeomorphProdOpens_fst_eq_homeomorphProd_fst (h : IsProductCollarChart k φ V ε)
    (y : h.sourceOpens) :
    (((h.homeomorphProdOpens y).1 : ↥((𝓡∂ (n + 1)).boundary M)) : M) =
      ((h.homeomorphProd ⟨y, h.mem_sourceOpens.1 y.property⟩).1 : M) :=
  (rfl)

/-- The normal component of the open-subspace local collar agrees with that of
`homeomorphProd`. -/
theorem coe_homeomorphProdOpens_snd_eq_homeomorphProd_snd (h : IsProductCollarChart k φ V ε)
    (y : h.sourceOpens) :
    ((h.homeomorphProdOpens y).2 : EuclideanHalfSpace 1) =
      ((h.homeomorphProd ⟨y, h.mem_sourceOpens.1 y.property⟩).2 : EuclideanHalfSpace 1) :=
  (rfl)

/-- The second component of the local collar is the normal coordinate.

Proved by `rfl` for the same reason as `coe_homeomorphBase`: `Homeomorph.Set.prod_apply` does
not match the `↥(V ×ˢ EuclideanHalfSpace.normalIio ε)` this composite passes through. -/
@[simp]
theorem coe_homeomorphProd_snd (h : IsProductCollarChart k φ V ε) (y : ↥φ.source) :
    ((h.homeomorphProd y).2 : EuclideanHalfSpace 1) = (φ y).2 := (rfl)

/-- **The first component of the local collar is the boundary retraction**: in coordinates it
sets the normal coordinate to zero. Together with `coe_homeomorphProd_snd` this pins the
homeomorphism down: it is the chart, read in the box. -/
@[simp]
theorem map_homeomorphProd_fst (h : IsProductCollarChart k φ V ε) (y : ↥φ.source) :
    φ ((h.homeomorphProd y).1 : M) = ((φ y).1, 0) := by
  exact φ.right_inv (h.fst_zero_mem_target y.property)

/-- The second component of the open-subspace local collar is the normal coordinate. -/
@[simp]
theorem coe_homeomorphProdOpens_snd (h : IsProductCollarChart k φ V ε)
    (y : h.sourceOpens) :
    ((h.homeomorphProdOpens y).2 : EuclideanHalfSpace 1) = (φ y).2 := by
  rw [coe_homeomorphProdOpens_snd_eq_homeomorphProd_snd, h.coe_homeomorphProd_snd]

/-- The first component of the open-subspace local collar is the boundary retraction in collar
coordinates. -/
@[simp]
theorem map_homeomorphProdOpens_fst (h : IsProductCollarChart k φ V ε)
    (y : h.sourceOpens) :
    φ (((h.homeomorphProdOpens y).1 : ↥((𝓡∂ (n + 1)).boundary M)) : M) =
      ((φ y).1, 0) := by
  rw [coe_homeomorphProdOpens_fst_eq_homeomorphProd_fst, h.map_homeomorphProd_fst]

end IsProductCollarChart

variable [IsManifold (𝓡∂ (n + 1)) k M]

/-- **Every boundary point has a product collar chart.** Shrinking the collar chart of the
preferred ambient chart until its target is a box `V × [0, ε)` is possible because the target is
open and the boundary point is read in it as a point of the zero slice, where the boxes are a
neighbourhood basis.

This is the local half of the collar neighbourhood theorem; the global statement patches these
boxes along the whole boundary. -/
theorem exists_isProductCollarChart_of_mem_boundary {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1))
      (V : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ),
      x ∈ φ.source ∧ IsProductCollarChart k φ V ε := by
  set e := chartAt (EuclideanHalfSpace (n + 1)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hxs : x ∈ (collarChart e).source := by rwa [collarChart_source]
  -- the boundary point is read in the collar chart as a point of the zero slice
  have hx0 : (collarChart e x).2 = 0 :=
    EuclideanHalfSpace.eq_zero_iff.2
      ((mem_boundary_iff_collarChart_snd_apply_zero_eq_zero hxe).1 hx)
  have hxt : ((collarChart e x).1, (collarChart e x).2) ∈ (collarChart e).target :=
    (collarChart e).map_source hxs
  -- shrink an ambient box to a box of the form `V × [0, ε)`
  obtain ⟨V, W, hV, hW, hxV, hxW, hVW⟩ :=
    isOpen_prod_iff.1 (collarChart e).open_target _ _ hxt
  obtain ⟨ε, hε, hεW⟩ :=
    EuclideanHalfSpace.exists_normalIio_subset hW (by rwa [← hx0])
  have hBopen : IsOpen (V ×ˢ EuclideanHalfSpace.normalIio ε) :=
    hV.prod (EuclideanHalfSpace.isOpen_normalIio ε)
  have hBsub : V ×ˢ EuclideanHalfSpace.normalIio ε ⊆ (collarChart e).target :=
    fun p hp ↦ hVW ⟨hp.1, hεW hp.2⟩
  set φ := ((collarChart e).symm.restrOpen _ hBopen).symm with hφ
  have hcoe : ⇑φ = ⇑(collarChart e) := by simp [hφ]
  have hcoe_symm : ⇑φ.symm = ⇑(collarChart e).symm := by simp [hφ]
  have hsource : φ.source = (collarChart e).source ∩ collarChart e ⁻¹' (V ×ˢ
      EuclideanHalfSpace.normalIio ε) := by
    simp [hφ]
  have htarget : φ.target = V ×ˢ EuclideanHalfSpace.normalIio ε := by
    have hinter : φ.target =
        (collarChart e).target ∩ (V ×ˢ EuclideanHalfSpace.normalIio ε) := by
      simp [hφ]
    rw [hinter, inter_eq_self_of_subset_right hBsub]
  have hxφ : x ∈ φ.source := by
    refine hsource ▸ ⟨hxs, hxV, ?_⟩
    rw [hx0]
    exact EuclideanHalfSpace.zero_mem_normalIio hε
  have hsub : φ.source ⊆ e.source := fun y hy ↦ by
    have hys := (hsource ▸ hy).1
    rwa [collarChart_source] at hys
  refine ⟨φ, V, ε, hxφ, hε, htarget, ?_, ?_, ?_⟩
  · rw [hcoe]
    exact (contMDiffOn_collarChart (IsManifold.chart_mem_maximalAtlas x)).mono hsub
  · rw [hcoe_symm, htarget]
    exact (contMDiffOn_collarChart_symm (IsManifold.chart_mem_maximalAtlas x)).mono hBsub
  · intro y hy
    rw [hcoe]
    exact mem_boundary_iff_collarChart_snd_apply_zero_eq_zero (hsub hy)

/-- **A local collar neighbourhood of a boundary point.** Every boundary point of a charted
space modeled on a Euclidean half-space has an open neighbourhood `U` homeomorphic to the product
of its part `U ∩ ∂M` of the boundary with a half-open interval `[0, ε)`.

This is the local collar; the collar neighbourhood theorem is the statement that the `U` can be
taken to be a single neighbourhood of the whole boundary, with `U ∩ ∂M = ∂M`. -/
theorem exists_homeomorph_prod_Ico_of_mem_boundary {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    ∃ (U : Set M) (ε : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < ε ∧
      Nonempty (↥U ≃ₜ ↥(U ∩ (𝓡∂ (n + 1)).boundary M) × ↥(Set.Ico (0 : ℝ) ε)) := by
  -- Take `k = 0`: every charted space is a `C^0` manifold, so no smoothness of `M` is assumed.
  obtain ⟨φ, V, ε, hxφ, h⟩ := exists_isProductCollarChart_of_mem_boundary (k := 0) hx
  exact ⟨φ.source, ε, φ.open_source, hxφ, h.height_pos,
    ⟨h.homeomorphProd.trans
      ((Homeomorph.refl _).prodCongr (EuclideanHalfSpace.homeomorphNormalIio ε))⟩⟩

end TauCeti
