/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Foliation.LeafwisePath
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrTarget
public import TauCeti.Logic.Equiv.PartialEquiv
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Foliation charts and plaques

A foliation chart of a foliation `F` of rank `k` is a chart `φ : U → P × Q` onto a product
`A × B` of a convex set `A ⊆ P` with a set `B ⊆ Q`, whose differential carries the tangent space
of `F` at every point of `U` onto the horizontal subspace `P × {0}`. Here `P` has dimension `k`,
the leaf dimension, and `Q` the codimension of `F`. The plaques of the chart are the slices
`φ⁻¹(A × {v})`, and the second coordinate `y ↦ (φ y).2` is its transverse projection. Foliation
charts are the local building blocks of the holonomy of a foliation: leafwise paths are slid along
plaques from one chart to the next.

The usual definition asks for a product of open balls; a convex horizontal factor is what the
plaque argument uses, and it also admits global linear charts such as `(x, y) ↦ (x, y - θx)` for
the lines of slope `θ` in `ℝ²`, whose target is all of `ℝ × ℝ`. The charts constructed here
through every point do have a ball, centred at the image of the point, as target.

## Main definitions

* `TauCeti.Foliation.IsFoliationChart F φ`: the partial diffeomorphism `φ : M → P × Q` is a
  foliation chart of `F`. Its plaques are the sets `φ.plaque v`, see `PartialEquiv.plaque` in
  `TauCeti.Logic.Equiv.PartialEquiv`.

## Main results

* `TauCeti.Foliation.IsFoliationChart.mem_distribution_iff`: a tangent vector at a point of the
  domain of a foliation chart is tangent to the foliation exactly when the chart sends it to a
  horizontal vector.
* `TauCeti.Foliation.IsFoliationChart.sameLeaf_of_snd_eq`: two points of the domain of a
  foliation chart with the same transverse coordinate lie on the same leaf, so that every plaque
  lies in one leaf (`TauCeti.Foliation.IsFoliationChart.sameLeaf_of_mem_plaque`).
* `TauCeti.Foliation.IsFoliationChart.snd_eq_of_mdifferentiableOn_of_tangent`: a curve tangent to
  `F` which stays in the domain of a foliation chart keeps a constant transverse coordinate, so it
  stays in one plaque (`TauCeti.Foliation.IsFoliationChart.mapsTo_plaque_of_tangent`).
* `TauCeti.Foliation.IsFoliationChart.curveVelocityWithin_symm_comp_mk_mem`: conversely, a curve
  with constant transverse coordinate in a foliation chart is tangent to `F`, and it is leafwise
  where its horizontal coordinate is `C¹`
  (`TauCeti.Foliation.IsFoliationChart.isLeafwiseAt_symm_comp_mk`).
* `TauCeti.Foliation.IsFoliationChart.countable_setOf_mem_slice`: a plaque of one foliation chart
  meets a transverse slice of another in countably many points.
* `TauCeti.Foliation.IsFoliationChart.finiteDimensional`: the horizontal factor of a foliation
  chart with nonempty domain is finite-dimensional.
* `TauCeti.Foliation.isFoliationChart_restrTarget_of_map_mfderiv_eq_ker_snd`: a chart flattening `F`
  onto the horizontal subspace restricts to a foliation chart onto any open box, with convex
  horizontal side, in its target.
* `TauCeti.Foliation.exists_isFoliationChart_of_map_mfderiv_eq_ker_snd`: a chart flattening `F`
  onto the horizontal subspace restricts to a foliation chart about any point of its domain.
* `TauCeti.Foliation.exists_isFoliationChart`: on a finite-dimensional manifold with
  boundaryless model, every point lies in the domain of a foliation chart whose target is a ball.
* `TauCeti.Foliation.isFoliationChart_ofSubmodule`: a linear equivalence carrying `S` onto the
  horizontal subspace is a global foliation chart of the foliation by the translates of `S`.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), 219–327,
  Section 2 (foliated charts and plaques).
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 1.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 19.
-/

public section

noncomputable section

open Filter Set Module
open TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ∞ω}

/-- The partial diffeomorphism `φ : M → P × Q` is a foliation chart of the foliation `F`: its target
is a product `A ×ˢ B` with `A` convex, and at every point of its source its differential carries
the tangent space of `F` onto the horizontal subspace `P × {0}`. The plaques of `φ` are the sets of
points of its source with a given second coordinate, see `PartialEquiv.plaque`. -/
structure IsFoliationChart (F : Foliation I n M k)
    (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) : Prop where
  /-- The target of the chart is a product of a convex horizontal factor with a transverse
  factor. -/
  exists_target_eq_prod : ∃ (A : Set P) (B : Set Q), Convex ℝ A ∧ φ.target = A ×ˢ B
  /-- The differential of the chart carries the tangent space of the foliation onto the
  horizontal subspace. -/
  map_mfderiv_distribution : ∀ y ∈ φ.source,
    (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) φ y).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q)

namespace IsFoliationChart

variable {F : Foliation I n M k} {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}

/-- The differential of the inverse of a foliation chart carries horizontal vectors to tangent
vectors of the foliation. -/
theorem mfderiv_symm_apply_mem (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) {w : P × Q}
    (hw : w ∈ φ.target) {v : P × Q} (hv : v.2 = 0) :
    mfderiv 𝓘(ℝ, P × Q) I φ.symm w v ∈ F.distribution (φ.symm w) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ φ.source, φ y = w := ⟨φ.symm w, φ.map_target hw, φ.right_inv hw⟩
  have h := φ.map_mfderiv_eq_comap_mfderivWithin_symm hm F.distribution hy
  rw [hφ.map_mfderiv_distribution y hy, φ.symm.mfderivWithin_source (φ.map_source hy)] at h
  have hv' : v ∈ LinearMap.ker (LinearMap.snd ℝ P Q) := LinearMap.mem_ker.2 hv
  rw [h] at hv'
  exact Submodule.mem_comap.1 hv'

/-- At a point of the domain of a foliation chart, a tangent vector is tangent to the foliation
exactly when the differential of the chart sends it to a horizontal vector. -/
theorem mem_distribution_iff (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) {y : M} (hy : y ∈ φ.source)
    {u : E} :
    u ∈ F.distribution y ↔ (mfderiv I 𝓘(ℝ, P × Q) φ y u : P × Q).2 = 0 := by
  have hmem : (mfderiv I 𝓘(ℝ, P × Q) φ y u : P × Q) ∈ LinearMap.ker (LinearMap.snd ℝ P Q) ↔
      u ∈ F.distribution y := by
    rw [← hφ.map_mfderiv_distribution y hy]
    -- The image of a submodule under a linear map has the image set as its carrier.
    exact (φ.isInvertible_mfderiv hm hy).injective.mem_set_image
  have hker (x : P × Q) : x ∈ LinearMap.ker (LinearMap.snd ℝ P Q) ↔ x.2 = 0 := LinearMap.mem_ker
  exact hmem.symm.trans (hker _)

/-- A horizontal segment between points of a foliation chart's target stays in the target. -/
theorem segment_subset_target_of_snd_eq (hφ : F.IsFoliationChart φ) {a b : P × Q}
    (ha : a ∈ φ.target) (hb : b ∈ φ.target) (h : a.2 = b.2) :
    segment ℝ a b ⊆ φ.target := by
  obtain ⟨A, B, hA, htarget⟩ := hφ.exists_target_eq_prod
  rw [htarget] at ha hb ⊢
  have hseg : segment ℝ a b ⊆ A ×ˢ {a.2} :=
    (hA.prod (convex_singleton _)).segment_subset
      ⟨ha.1, rfl⟩ ⟨hb.1, mem_singleton_iff.2 h.symm⟩
  exact hseg.trans (prod_mono subset_rfl (singleton_subset_iff.2 ha.2))

/-- A curve `u ↦ φ.symm (p u, w)` that is horizontal in a foliation chart has velocity tangent to
the foliation wherever its horizontal coordinate `p` is differentiable. -/
theorem curveVelocityWithin_symm_comp_mk_mem (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    {p : ℝ → P} {w : Q} {s : Set ℝ} {t : ℝ} (hp : DifferentiableWithinAt ℝ p s t)
    (hs : UniqueDiffWithinAt ℝ s t) (ht : (p t, w) ∈ φ.target) :
    curveVelocityWithin I (fun u ↦ φ.symm (p u, w)) s t ∈ F.distribution (φ.symm (p t, w)) := by
  have hd : HasDerivWithinAt (fun u ↦ (p u, w)) (derivWithin p s t, 0) s t :=
    hp.hasDerivWithinAt.prodMk (hasDerivWithinAt_const t s w)
  have hc : (fun u ↦ φ.symm (p u, w)) = φ.symm ∘ fun u ↦ (p u, w) := rfl
  rw [hc, curveVelocityWithin_map (φ.symm.mdifferentiableAt hm ht) hs
    hd.differentiableWithinAt.mdifferentiableWithinAt, curveVelocityWithin_eq_derivWithin,
    hd.derivWithin hs]
  exact hφ.mfderiv_symm_apply_mem hm ht rfl

/-- A curve `u ↦ φ.symm (p u, w)` with constant transverse coordinate in a foliation chart, whose
horizontal coordinate `p` is `C¹` within `[0, 1]` at `t`, is leafwise at `t`. -/
theorem isLeafwiseAt_symm_comp_mk (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) {p : ℝ → P} {w : Q}
    {t : ℝ} (hp : ContDiffWithinAt ℝ 1 p (Icc 0 1) t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hpt : (p t, w) ∈ φ.target) :
    F.IsLeafwiseAt (fun u ↦ φ.symm (p u, w)) t :=
  isLeafwiseAt_iff.2
    ⟨((φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hpt)).of_le hm).comp_contMDiffWithinAt
        t (hp.prodMk contDiffWithinAt_const).contMDiffWithinAt,
      hφ.curveVelocityWithin_symm_comp_mk_mem (zero_lt_one.trans_le hm).ne'
        (hp.differentiableWithinAt one_ne_zero) (uniqueDiffOn_Icc zero_lt_one t ht) hpt⟩

/-- The inverse image of a horizontal segment contained in the chart target is a leafwise path.
The segment can be taken in a smaller convex region of the target, for example to keep the path
in the overlap with a second chart. -/
theorem isLeafwisePath_symm_comp_lineMap (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m)
    {a b : P × Q} (hsnd : a.2 = b.2)
    (hseg : segment ℝ a b ⊆ φ.target) :
    F.IsLeafwisePath (φ.symm ∘ AffineMap.lineMap a b) := by
  have hl (u : ℝ) : AffineMap.lineMap a b u = (AffineMap.lineMap a.1 b.1 u, a.2) := by
    simp [Prod.ext_iff, AffineMap.fst_lineMap, AffineMap.snd_lineMap, hsnd]
  have hc : φ.symm ∘ AffineMap.lineMap a b = fun u ↦ φ.symm (AffineMap.lineMap a.1 b.1 u, a.2) :=
    funext fun u ↦ congrArg φ.symm (hl u)
  rw [hc]
  exact isLeafwisePath_iff_forall_isLeafwiseAt.2 fun t ht ↦
    hφ.isLeafwiseAt_symm_comp_mk hm (AffineMap.contDiff_lineMap _ _).contDiffWithinAt ht
      (hl t ▸ hseg (lineMap_mem_segment ℝ a b ht))

/-- **Plaques lie in leaves.** Two points of the domain of a foliation chart with the same
transverse coordinate lie on the same leaf. -/
theorem sameLeaf_of_snd_eq (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) {y z : M}
    (hy : y ∈ φ.source) (hz : z ∈ φ.source) (h : (φ y).2 = (φ z).2) : F.SameLeaf y z := by
  have hpath := hφ.isLeafwisePath_symm_comp_lineMap hm h
    (hφ.segment_subset_target_of_snd_eq (φ.map_source hy) (φ.map_source hz) h)
  have heq := hpath.sameLeaf (s := 0) (t := 1) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simpa [hy, hz] using heq

/-- **Plaques lie in leaves.** Two points of the same plaque of a foliation chart lie on the same
leaf. -/
theorem sameLeaf_of_mem_plaque (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) {v : Q} {y z : M}
    (hy : y ∈ φ.plaque v) (hz : z ∈ φ.plaque v) : F.SameLeaf y z := by
  rw [PartialEquiv.mem_plaque] at hy hz
  exact hφ.sameLeaf_of_snd_eq hm hy.1 hz.1 (hy.2.trans hz.2.symm)

/-- **A leafwise path in a chart stays in one plaque.** A curve which is differentiable on a
compact interval, tangent to the foliation there, and stays in the domain of a foliation chart has
a constant transverse coordinate. -/
theorem snd_eq_of_mdifferentiableOn_of_tangent (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    {γ : ℝ → M} {a b s t : ℝ} (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b))
    (htan : ∀ u ∈ Icc a b, curveVelocityWithin I γ (Icc a b) u ∈ F.distribution (γ u))
    (hsrc : MapsTo γ (Icc a b) φ.source) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (φ (γ s)).2 = (φ (γ t)).2 := by
  obtain hab | hab := (hs.1.trans hs.2).lt_or_eq
  · -- The transverse coordinate `Prod.snd ∘ φ ∘ γ` has zero derivative on `[a, b]`.
    have hg : DifferentiableOn ℝ (φ ∘ γ) (Icc a b) :=
      mdifferentiableOn_iff_differentiableOn.1 ((φ.mdifferentiableOn hm).comp hγ hsrc)
    have hconst := constant_of_derivWithin_zero
      ((ContinuousLinearMap.snd ℝ P Q).differentiable.comp_differentiableOn hg) (fun u hu ↦ ?_)
    · exact (hconst s hs).trans (hconst t ht).symm
    have hu' : u ∈ Icc a b := Ico_subset_Icc_self hu
    have hud : UniqueDiffWithinAt ℝ (Icc a b) u := uniqueDiffOn_Icc hab u hu'
    rw [((ContinuousLinearMap.snd ℝ P Q).hasFDerivAt.comp_hasDerivWithinAt u
      (hg u hu').hasDerivWithinAt).derivWithin hud, ← curveVelocityWithin_eq_derivWithin,
      curveVelocityWithin_map (φ.mdifferentiableAt hm (hsrc hu')) hud (hγ u hu')]
    have hmem := Submodule.mem_map_of_mem (f := (mfderiv I 𝓘(ℝ, P × Q) φ (γ u)).toLinearMap)
      (htan u hu')
    rw [hφ.map_mfderiv_distribution _ (hsrc hu')] at hmem
    -- The tangent space of `P × Q` is `P × Q`, on which `ContinuousLinearMap.snd` and
    -- `LinearMap.snd` are both `Prod.snd`.
    exact LinearMap.mem_ker.1 hmem
  · have hs' : s = a := le_antisymm (hab ▸ hs.2) hs.1
    have ht' : t = a := le_antisymm (hab ▸ ht.2) ht.1
    rw [hs', ht']

/-- **A leafwise path in a chart stays in one plaque.** A curve which is differentiable on a
compact interval `[a, b]`, tangent to the foliation there, and stays in the domain of a foliation
chart maps `[a, b]` into the plaque of its starting point. -/
theorem mapsTo_plaque_of_tangent (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    {γ : ℝ → M} {a b : ℝ} (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b))
    (htan : ∀ u ∈ Icc a b, curveVelocityWithin I γ (Icc a b) u ∈ F.distribution (γ u))
    (hsrc : MapsTo γ (Icc a b) φ.source) :
    MapsTo γ (Icc a b) (φ.plaque (φ (γ a)).2) := fun _ hs ↦
  PartialEquiv.mem_plaque.2 ⟨hsrc hs, hφ.snd_eq_of_mdifferentiableOn_of_tangent hm hγ htan hsrc hs
    (left_mem_Icc.2 (hs.1.trans hs.2))⟩

/-- A subinterval of a leafwise path that stays in the source of a foliation chart has constant
transverse coordinate. -/
theorem snd_eq_of_isLeafwisePath (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) {γ : ℝ → M}
    (hγ : F.IsLeafwisePath γ) {a b : ℝ} (hab : Icc a b ⊆ Icc 0 1)
    (hsrc : MapsTo γ (Icc a b) φ.source) (hle : a ≤ b) :
    (φ (γ a)).2 = (φ (γ b)).2 := by
  obtain hlt | rfl := hle.lt_or_eq
  · have hd := hγ.contMDiffOn.mdifferentiableOn one_ne_zero
    refine hφ.snd_eq_of_mdifferentiableOn_of_tangent hm (hd.mono hab) ?_ hsrc
      (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le)
    intro t ht
    rw [curveVelocityWithin_subset hab (uniqueDiffOn_Icc hlt t ht) (hd t (hab ht))]
    exact hγ.curveVelocityWithin_mem (hab ht)
  · rfl

variable {P' Q' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {m' : ℕ∞ω}
  {ψ : PartialDiffeomorph I 𝓘(ℝ, P' × Q') M (P' × Q') m'}

-- The chart-independence argument below adapts Tau Ceti PR #56723:
-- https://github.com/TauCetiProject/TauCeti/pull/56723
private theorem exists_mem_nhds_snd_eq_imp (hφ : F.IsFoliationChart φ)
    (hψ : F.IsFoliationChart ψ) (hm : 1 ≤ m) (hm' : m' ≠ 0) {x : M}
    (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, (φ y).2 = (φ z).2 → (ψ y).2 = (ψ z).2 := by
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' ψ.source) :=
    φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_target ψ.open_source
  have hmem : φ x ∈ φ.target ∩ φ.symm ⁻¹' ψ.source := by
    refine ⟨φ.map_source hx, mem_preimage.mpr ?_⟩
    rwa [PartialDiffeomorph.symm_toPartialEquiv, φ.toPartialEquiv.left_inv hx]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (φ x) hmem
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r,
    inter_mem (φ.open_source.mem_nhds hx)
      ((φ.contMDiffOn.continuousOn.continuousAt (φ.open_source.mem_nhds hx))
        (Metric.ball_mem_nhds _ hr)), ?_⟩
  intro y hy z hz heq
  -- Join the two points by a horizontal segment in a ball contained in the chart overlap.
  have hseg := (convex_ball (φ x) r).segment_subset hy.2 hz.2
  have hpath := hφ.isLeafwisePath_symm_comp_lineMap hm heq
    (hseg.trans (hball.trans inter_subset_left))
  have hsrc : MapsTo (φ.symm ∘ AffineMap.lineMap (φ y) (φ z)) (Icc (0 : ℝ) 1) ψ.source :=
    fun _ ht ↦ (hball (hseg (lineMap_mem_segment ℝ (φ y) (φ z) ht))).2
  have heq := hψ.snd_eq_of_isLeafwisePath hm' hpath Subset.rfl hsrc zero_le_one
  simpa [hy.1, hz.1] using heq

/-- Near a point in the overlap of two foliation charts, equality of transverse coordinates
in one chart is equivalent to equality of transverse coordinates in the other. -/
theorem exists_mem_nhds_snd_eq_iff (hφ : F.IsFoliationChart φ) (hψ : F.IsFoliationChart ψ)
    (hm : 1 ≤ m) (hm' : 1 ≤ m') {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, (φ y).2 = (φ z).2 ↔ (ψ y).2 = (ψ z).2 := by
  obtain ⟨V, hV, hforward⟩ :=
    hφ.exists_mem_nhds_snd_eq_imp hψ hm (zero_lt_one.trans_le hm').ne' hx hx'
  obtain ⟨W, hW, hbackward⟩ :=
    hψ.exists_mem_nhds_snd_eq_imp hφ hm' (zero_lt_one.trans_le hm).ne' hx' hx
  exact ⟨V ∩ W, inter_mem hV hW, fun y hy z hz ↦
    ⟨hforward y hy.1 z hz.1, hbackward y hy.2 z hz.2⟩⟩

/-- The horizontal factor `P` of a foliation chart with nonempty domain is finite-dimensional: it is
the image of a tangent space of the foliation under the differential of the chart. -/
theorem finiteDimensional (hφ : F.IsFoliationChart φ) (hne : φ.source.Nonempty) :
    FiniteDimensional ℝ P := by
  obtain ⟨y, hy⟩ := hne
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  obtain ⟨U, -, hyU, X, hX⟩ := isContMDiffDistribution_iff.1 F.isContMDiffDistribution y
  have : Module.Finite ℝ (F.distribution y) := hX.span_eq hyU ▸ .span_of_finite ℝ (finite_range _)
  have hker := Module.Finite.map (F.distribution y) (mfderiv I 𝓘(ℝ, P × Q) φ y).toLinearMap
  rw [hφ.map_mfderiv_distribution y hy] at hker
  have : Module.Finite ℝ (LinearMap.ker (LinearMap.snd ℝ P Q)) := hker
  exact .of_surjective ((LinearMap.fst ℝ P Q).domRestrict (LinearMap.ker (LinearMap.snd ℝ P Q)))
    fun a ↦ ⟨⟨(a, 0), rfl⟩, rfl⟩

/-- A plaque of a foliation chart `φ` meets a transverse slice `{y ∈ ψ.source | (ψ y).1 = a}` of
another foliation chart `ψ` in countably many points: near a point of the intersection the plaques
of the two charts agree, and a plaque of `ψ` meets the slice once. -/
theorem countable_setOf_mem_slice (hφ : F.IsFoliationChart φ)
    (hψ : F.IsFoliationChart ψ) (hm : 1 ≤ m) (hm' : 1 ≤ m') (a : P') (v : Q) :
    {b : P | (b, v) ∈ φ.target ∧ φ.symm (b, v) ∈ ψ.source ∧
      (ψ (φ.symm (b, v))).1 = a}.Countable := by
  obtain hempty | ⟨b₀, hb₀, -⟩ := eq_empty_or_nonempty {b : P | (b, v) ∈ φ.target ∧
      φ.symm (b, v) ∈ ψ.source ∧ (ψ (φ.symm (b, v))).1 = a}
  · exact hempty ▸ countable_empty
  have : FiniteDimensional ℝ P := hφ.finiteDimensional ⟨_, φ.map_target hb₀⟩
  have : ProperSpace P := FiniteDimensional.proper_real P
  refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_iff_forall_mem_exists_isOpen.2 ?_)
  rintro b ⟨hb, hbψ, hba⟩
  obtain ⟨U, hU, he⟩ := hφ.exists_mem_nhds_snd_eq_iff hψ hm hm' (φ.map_target hb) hbψ
  have hcont : ContinuousAt (fun c : P ↦ φ.symm (c, v)) b :=
    (φ.symm.contMDiffOn.continuousOn.continuousAt (φ.open_target.mem_nhds hb)).comp
      (f := fun c : P ↦ (c, v)) (by fun_prop)
  obtain ⟨V, hVU, hV, hbV⟩ := mem_nhds_iff.1 (hcont hU)
  refine ⟨V, hV, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hbV, hb, hbψ, hba⟩)⟩
  rintro c ⟨hcV, hc, hcψ, hca⟩
  have hrb : φ (φ.symm (b, v)) = (b, v) := φ.right_inv hb
  have hrc : φ (φ.symm (c, v)) = (c, v) := φ.right_inv hc
  -- Near `φ.symm (b, v)` the plaques of the two charts agree, so `ψ` takes the same value.
  have hsnd := (he _ (hVU hcV) _ (hVU hbV)).1 (by rw [hrb, hrc])
  have hψe := ψ.injOn hcψ hbψ (Prod.ext (hca.trans hba.symm) hsnd)
  exact congrArg Prod.fst (φ.symm.injOn hc hb hψe)

end IsFoliationChart

/-- **Restricting a flattening chart to a box.** If the differential of a partial diffeomorphism
`Φ : M → P × Q` carries the tangent space of `F` onto the horizontal subspace `P × {0}` throughout
its source, and the target of `Φ` contains the product `A ×ˢ B` of a convex open set `A` and an open
set `B`, then the restriction of `Φ` with target `A ×ˢ B` is a foliation chart of `F`. -/
theorem isFoliationChart_restrTarget_of_map_mfderiv_eq_ker_snd (F : Foliation I n M k)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m)
    (hΦ : ∀ y ∈ Φ.source, (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) Φ y).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q))
    {A : Set P} {B : Set Q} (hA : Convex ℝ A) (hAo : IsOpen A) (hBo : IsOpen B)
    (hAB : A ×ˢ B ⊆ Φ.target) :
    F.IsFoliationChart (Φ.restrTarget (A ×ˢ B) (hAo.prod hBo)) where
  exists_target_eq_prod := ⟨A, B, hA, by rw [Φ.restrTarget_target, inter_eq_right.2 hAB]⟩
  map_mfderiv_distribution y hy := by
    rw [Φ.restrTarget_source] at hy
    rw [Φ.coe_restrTarget]
    exact hΦ y hy.1

/-- A partial diffeomorphism `Φ : M → P × Q` whose differential carries the tangent space of `F`
onto the horizontal subspace `P × {0}` throughout its source restricts, around any point `x` of its
source, to a foliation chart of `F` whose target is a ball centred at `Φ x`. -/
theorem exists_isFoliationChart_of_map_mfderiv_eq_ker_snd (F : Foliation I n M k)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m)
    (hΦ : ∀ y ∈ Φ.source, (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) Φ y).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q))
    {x : M} (hx : x ∈ Φ.source) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) (r : ℝ), F.IsFoliationChart φ ∧
      x ∈ φ.source ∧ 0 < r ∧ φ.target = Metric.ball (φ x) r ∧ φ.source ⊆ Φ.source ∧
        (φ : M → P × Q) = Φ := by
  -- Restrict to a ball about `Φ x` inside the target of `Φ`, which is a product of balls.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
  rw [← Prod.eta (Φ x), ← ball_prod_same] at hball
  refine ⟨_, r, F.isFoliationChart_restrTarget_of_map_mfderiv_eq_ker_snd Φ hΦ (convex_ball _ r)
    Metric.isOpen_ball Metric.isOpen_ball hball, ?_, hr, ?_, ?_, Φ.coe_restrTarget _⟩
  · rw [Φ.restrTarget_source]
    exact ⟨hx, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  · rw [Φ.restrTarget_target, Φ.coe_restrTarget, inter_eq_right.2 hball, ball_prod_same]
  · rw [Φ.restrTarget_source]
    exact inter_subset_left

/-- If the differential of `ψ` carries the tangent spaces of `F` onto the horizontal subspace,
then the domains of its restrictions to balls centred at `ψ x` form a neighbourhood basis at `x`.
Each restriction is a foliation chart. -/
theorem nhds_basis_isFoliationChart_of_map_mfderiv_eq_ker_snd (F : Foliation I n M k)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hψ : ∀ y ∈ ψ.source, (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) ψ y).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q))
    {x : M} (hx : x ∈ ψ.source) :
    (𝓝 x).HasBasis (fun φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m ↦
      F.IsFoliationChart φ ∧ x ∈ φ.source ∧ (∃ r > 0, φ.target = Metric.ball (φ x) r) ∧
      φ.source ⊆ ψ.source ∧ (φ : M → P × Q) = ψ) (fun φ ↦ φ.source) := by
  refine (nhds_basis_opens x).to_hasBasis' ?_ fun φ hφ ↦ φ.open_source.mem_nhds hφ.2.1
  rintro U ⟨hxU, hU⟩
  have hsrc := ψ.restrOpen_source hU
  obtain ⟨φ, r, hφ, hxφ, hr, hball, hsub, he⟩ :=
    F.exists_isFoliationChart_of_map_mfderiv_eq_ker_snd (ψ.restrOpen U hU)
      (fun y hy ↦ by
        rw [PartialDiffeomorph.coe_restrOpen]
        exact hψ y ((hsrc ▸ hy) : y ∈ ψ.source ∩ U).1)
      (x := x) (hsrc ▸ ⟨hx, hxU⟩)
  rw [hsrc] at hsub
  exact ⟨φ, ⟨hφ, hxφ, ⟨r, hr, hball⟩, hsub.trans inter_subset_left,
    he.trans (ψ.coe_restrOpen hU)⟩, hsub.trans inter_subset_right⟩

/-- **Foliation charts exist.** On a manifold modelled on a finite-dimensional real space without
boundary, every point `x` lies in the domain of a `C^m` foliation chart of a `C^n` foliation `F`
of rank `k`, for `1 ≤ m ≤ n`, with values in any product `P × Q` where `P` has the leaf dimension
`k` and `P × Q` has the dimension of the model (so `Q` has the codimension); its target is a ball
centred at the image of `x`. -/
theorem exists_isFoliationChart [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ Q] (F : Foliation I n M k) {m : ℕ∞} (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) ≤ n)
    (hP : finrank ℝ P = k) (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E) (x : M) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) (r : ℝ),
      F.IsFoliationChart φ ∧ x ∈ φ.source ∧ 0 < r ∧ φ.target = Metric.ball (φ x) r := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold I m M := .of_le (n := n + 1) (hmn.trans le_self_add)
  have : IsManifold I ((m : ℕ∞ω) + 1) M := .of_le (n := n + 1) (by gcongr)
  have hm0 : (m : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hm : (1 : ℕ∞ω) ≤ m)).ne'
  -- A flat chart `e` at `x`, carrying the tangent spaces of `F` onto a fixed subspace `W`.
  obtain ⟨e, W, he, hxe, hW, hflat⟩ := F.isInvolutiveDistribution.exists_flatChart hm
    (by gcongr) (F.isContMDiffDistribution.of_le hmn)
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  -- A linear equivalence `L` carrying `W` onto the horizontal subspace of `P × Q`.
  obtain ⟨L₀, hL₀⟩ := W.exists_linearEquiv_map_eq_ker_snd (hW.trans hP.symm) hPQ
  let L : E ≃L[ℝ] P × Q := L₀.toContinuousLinearEquiv
  have hLW : W.map (L : E →L[ℝ] P × Q).toLinearMap = LinearMap.ker (LinearMap.snd ℝ P Q) := by
    rwa [← LinearEquiv.coe_toContinuousLinearEquiv L₀] at hL₀
  -- The flat chart followed by `L`, as a partial diffeomorphism to `P × Q`.
  let Φ₁ := e.toPartialDiffeomorphOfMemMaximalAtlas he
  have hΦ₁ : (Φ₁ : M → E) = I ∘ e :=
    funext (OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_apply (I := I) e he)
  let Φ := Φ₁.trans (L.toPartialDiffeomorph (n := m))
  have hΦsrc : Φ.source = e.source := by
    simp [Φ, Φ₁]
  have hL (w : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, P × Q) (L.toPartialDiffeomorph (n := m)) w =
      (L : E →L[ℝ] P × Q) := by
    rw [ContinuousLinearEquiv.coe_toPartialDiffeomorph, mfderiv_eq_fderiv]
    exact L.fderiv
  -- The differential of `Φ` is `L` after that of the flat chart.
  have hΦ (y : M) (hy : y ∈ Φ.source) :
      (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) Φ y).toLinearMap =
        LinearMap.ker (LinearMap.snd ℝ P Q) := by
    rw [PartialDiffeomorph.mfderiv_trans _ _ hm0 hy, hL, hΦ₁]
    -- The linear map underlying a composite of continuous linear maps is the composite.
    exact (Submodule.map_comp _ _ (F.distribution y)).trans
      ((congrArg _ (hflat y (hΦsrc ▸ hy))).trans hLW)
  obtain ⟨φ, r, hφ, hxφ, hr, htarget, -⟩ :=
    exists_isFoliationChart_of_map_mfderiv_eq_ker_snd F Φ hΦ (hΦsrc ▸ hxe)
  exact ⟨φ, r, hφ, hxφ, hr, htarget⟩

/-- **Linear foliation charts.** A linear equivalence `L : E ≃ P × Q` carrying the subspace `S`
onto the horizontal subspace `P × {0}` is a foliation chart, defined on all of `E`, of the
foliation of `E` by the translates of `S`. -/
theorem isFoliationChart_ofSubmodule (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hn : 1 ≤ n)
    (L : E ≃L[ℝ] P × Q) (hL : S.map (L : E →L[ℝ] P × Q).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q)) :
    (ofSubmodule S hn).IsFoliationChart (L.toPartialDiffeomorph (n := m)) where
  exists_target_eq_prod := ⟨univ, univ, convex_univ, by simp⟩
  map_mfderiv_distribution y _ := by
    rw [ofSubmodule_distribution, ContinuousLinearEquiv.coe_toPartialDiffeomorph,
      mfderiv_eq_fderiv, L.fderiv]
    -- The tangent spaces of `E` and `P × Q` are `E` and `P × Q`, so this is `hL`.
    exact hL

end Foliation

end TauCeti
