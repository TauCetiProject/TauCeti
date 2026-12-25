/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.AreaDisc
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Gluing
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Topology.ContinuousOn.ClosedGraph

/-!
# Capping a standard end of a four-manifold by `S² × S²`

Let `X` be a manifold modelled on `ℂ × ℂ = ℝ⁴` which is standard at infinity: a partial
diffeomorphism `φ : ℂ × ℂ ⇀ X` has image a neighbourhood of infinity of `X`, and `φ` and its inverse
send infinity to infinity (`TauCeti.IsStandardEnd`). Precisely, the part of `X` outside the image of
`φ` is compact, and `φ` and its inverse both send points near infinity to points near infinity.
The last two conditions are not implied by the first: the inverse stereographic chart
`ℂ × ℂ → S⁴` satisfies it but sends infinity to the north pole, and so does a radial
diffeomorphism of `ℂ × ℂ` minus a closed ball onto itself exchanging the sphere with infinity.
None of the conditions asks `φ` to be defined near infinity of `ℂ × ℂ`; the constructions below
assume this separately.

This file compactifies `X` by cutting off its end and capping it with `S²(a) × S²(a)`, the product
of two spheres of area `a`, as in Gromov's recognition of the standard symplectic `ℝ⁴`. The norm of
`ℂ × ℂ` is the maximum of the norms of the coordinates, so its balls are polydiscs. The **polydisc
chart** `TauCeti.areaPolydiscChart a` of `S²(a) × S²(a)`, the product of two disc charts
`OnePoint.areaDiscChart a`, maps `(S² ∖ ∞) × (S² ∖ ∞)` onto the polydisc of radius `√(a / π)`. It
pulls the standard form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` back to the product form `a • ω_FS ⊕ a • ω_FS`
(`TauCeti.eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart`).

Choose radii `r < R` with `R > 0` such that `φ` is defined at every point of norm greater than `r`,
and an area `a` with `R < √(a / π)`, that is `π R² < a`. The two pieces are open:

* the **core** `TauCeti.IsStandardEnd.core`: the points of `X` which are not of the form `φ z` with
  `‖z‖ ≥ R`. The image under `φ` of `{‖z‖ ≥ R}` is closed in `X`
  (`TauCeti.IsStandardEnd.isClosed_image`), because `φ` sends infinity to infinity;
* the **cap** `TauCeti.polydiscCap`: the points of `S²(a) × S²(a)` outside the closed polydisc of
  radius `r`. It contains the two spheres `{∞} × S²` and `S² × {∞}`.

They are glued along the annulus `r < ‖z‖ < R`, identifying the point of the cap with polydisc
coordinate `z` with the point `φ z` of the core (`TauCeti.IsStandardEnd.capGlueMap`). The result is
the **capped manifold** `TauCeti.IsStandardEnd.CapCompactification`. It is a smooth manifold, by the
gluing of manifolds along a partial diffeomorphism. It is Hausdorff: the overlap is cut along the
closed polydisc of radius `r` on the cap side and along the sphere of radius `R` on the core side,
so the gluing map extends continuously to the cap points with `‖z‖ ≤ R`, and the extension sends
the sphere `‖z‖ = R` outside the core (`TauCeti.isClosed_graphOn_of_continuousOn`). Gluing the open
pieces along their common open annulus without these cuts would not be Hausdorff. It is compact,
being covered by the part `‖φ⁻¹ x‖ ≤ ρ` of the core and the part `‖z‖ ≥ ρ` of the cap, for any
`r < ρ < R`. The first is compact because the complement of the end is compact and `φ⁻¹` sends
infinity to infinity, the second because it is closed in `S²(a) × S²(a)`.

If `φ` pulls a two-form `σ` on `X` back to the standard form, then on the overlap the gluing map
pulls the restriction of `σ` to the core back to the restriction of the product form to the cap
(`TauCeti.IsStandardEnd.mpullback_capGlueMap_apply`). The two restrictions therefore glue to a
two-form `TauCeti.IsStandardEnd.capCompactificationForm` on the capped manifold, symplectic when
`σ` is (`TauCeti.IsStandardEnd.isSymplectic_capCompactificationForm`). This is the closed
symplectic manifold `X′` of the relative form of Gromov's theorem, whose two spheres at infinity
seed the rulings by holomorphic spheres.

## Main definitions

* `TauCeti.areaPolydiscChart`: the polydisc chart of `S²(a) × S²(a)`.
* `TauCeti.IsStandardEnd`: the image of `φ` is a neighbourhood of infinity of `X`, and `φ` and
  its inverse send infinity to infinity.
* `TauCeti.IsStandardEnd.core`, `TauCeti.polydiscCap`: the two open pieces.
* `TauCeti.IsStandardEnd.capGlueMap`: the partial diffeomorphism along which they are glued.
* `TauCeti.IsStandardEnd.CapCompactification`: the capped manifold, a compact Hausdorff smooth
  manifold.
* `TauCeti.IsStandardEnd.capCompactificationForm`: the glued two-form.

## Main results

* `TauCeti.eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart`: the polydisc chart is
  symplectic.
* `TauCeti.prodMk_mem_polydiscCap_of_snd`, `TauCeti.prodMk_mem_polydiscCap_of_fst`: the leaves
  of `S² × S²` near infinity lie in the cap.
* `TauCeti.IsStandardEnd.isClosed_image`: the part of the end beyond any radius is closed.
* `TauCeti.IsStandardEnd.mem_capGlueMap_source`, `TauCeti.IsStandardEnd.coe_capGlueMap_apply`:
  the overlap is the annulus, and the gluing map is `φ` in polydisc coordinates.
* `TauCeti.IsStandardEnd.glueInl_capGlueMap_eq_glueInr_iff`: the points of the core and of the cap
  which are identified, in polydisc coordinates.
* `TauCeti.IsStandardEnd.isClosed_graphOn_capGlueMap`: the gluing map has closed graph, so the
  capped manifold is Hausdorff.
* `TauCeti.IsStandardEnd.exists_isCompact_union_eq_univ`: the capped manifold is covered by two
  compact pieces, so it is compact.
* `TauCeti.IsStandardEnd.mpullback_capGlueMap_apply`: the gluing map is symplectic.
* `TauCeti.IsStandardEnd.isNondegenerate_capCompactificationForm`,
  `TauCeti.IsStandardEnd.isSymplectic_capCompactificationForm`: the glued form is nondegenerate,
  respectively symplectic, when the form of `X` is.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347 (the recognition of the standard symplectic `ℝ⁴`).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

noncomputable section

open Set Metric Filter Topology TopologicalSpace OpenPartialHomeomorph
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-! ### The polydisc chart of `S²(a) × S²(a)` -/

section Cap

variable (a : ℝ)

/-- **The polydisc chart of `S²(a) × S²(a)`**: the product of two copies of the disc chart
`OnePoint.areaDiscChart a` of the sphere of area `a`. For `a > 0` it maps `(S² ∖ ∞) × (S² ∖ ∞)`
onto the polydisc `ball 0 √(a / π)` of `ℂ × ℂ` (`TauCeti.areaPolydiscChart_target`), whose norm is
the maximum of the norms of the coordinates, and it pulls the standard form
`dx₁ ∧ dy₁ + dx₂ ∧ dy₂` back to the product form `a • ω_FS ⊕ a • ω_FS`
(`TauCeti.eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart`). -/
def areaPolydiscChart :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) ∞ :=
  (OnePoint.areaDiscChart a).prod (OnePoint.areaDiscChart a)

variable {a}

/-- The polydisc chart is the disc chart on each factor. -/
@[simp]
theorem areaPolydiscChart_apply (y : OnePoint ℂ × OnePoint ℂ) :
    areaPolydiscChart a y = (OnePoint.areaDiscChart a y.1, OnePoint.areaDiscChart a y.2) :=
  PartialDiffeomorph.prod_apply _ _ y

/-- The inverse of the polydisc chart is the inverse of the disc chart on each factor. It is
stated for `(areaPolydiscChart a).toPartialEquiv.symm`, the form to which `simp` rewrites
`(areaPolydiscChart a).symm` by `PartialDiffeomorph.symm_toPartialEquiv`. -/
@[simp]
theorem areaPolydiscChart_toPartialEquiv_symm_apply (z : ℂ × ℂ) :
    (areaPolydiscChart a).toPartialEquiv.symm z =
      ((OnePoint.areaDiscChart a).symm z.1, (OnePoint.areaDiscChart a).symm z.2) := by
  rw [← PartialDiffeomorph.symm_toPartialEquiv, areaPolydiscChart, PartialDiffeomorph.prod_symm,
    PartialDiffeomorph.prod_apply]

/-- The source of the polydisc chart is the product of two spheres minus `∞`. -/
@[simp]
theorem areaPolydiscChart_source :
    (areaPolydiscChart a).source =
      ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) ×ˢ ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) := by
  rw [areaPolydiscChart, PartialDiffeomorph.prod_source, OnePoint.areaDiscChart_source]

/-- A point lies in the source of the polydisc chart exactly when both of its coordinates lie in
the source of the disc chart. -/
theorem mem_areaPolydiscChart_source_iff {y : OnePoint ℂ × OnePoint ℂ} :
    y ∈ (areaPolydiscChart a).source ↔
      y.1 ∈ (OnePoint.areaDiscChart a).source ∧ y.2 ∈ (OnePoint.areaDiscChart a).source := by
  rw [areaPolydiscChart, PartialDiffeomorph.prod_source, mem_prod]

/-- For `a > 0`, the target of the polydisc chart is the polydisc of radius `√(a / π)`. -/
theorem areaPolydiscChart_target (ha : 0 < a) :
    (areaPolydiscChart a).target = ball 0 √(a / Real.pi) := by
  rw [areaPolydiscChart, PartialDiffeomorph.prod_target, OnePoint.areaDiscChart_target ha,
    ball_prod_same, Prod.mk_zero_zero]

/-- For `a > 0`, a point lies in the target of the polydisc chart exactly when its norm, the
maximum of the norms of its coordinates, is less than `√(a / π)`. -/
theorem mem_areaPolydiscChart_target (ha : 0 < a) {z : ℂ × ℂ} :
    z ∈ (areaPolydiscChart a).target ↔ ‖z‖ < √(a / Real.pi) := by
  rw [areaPolydiscChart_target ha, mem_ball_zero_iff]

/-- The complement of the source of the polydisc chart is the union of the two spheres
`{∞} × S²` and `S² × {∞}` at infinity. -/
theorem compl_areaPolydiscChart_source : (areaPolydiscChart a).sourceᶜ =
    {OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty} := by
  rw [areaPolydiscChart_source, compl_prod_eq_union, compl_compl]

/-- **The polydisc chart is symplectic.** For `a > 0`, at every point of its source the polydisc
chart pulls the standard form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` of `ℂ × ℂ` back to the product form
`a • ω_FS ⊕ a • ω_FS` of `S²(a) × S²(a)`. -/
theorem eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart (ha : 0 < a)
    {y : OnePoint ℂ × OnePoint ℂ} (hy : y ∈ (areaPolydiscChart a).source)
    (v w : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) y) :
    ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).eval₂ y v w =
      stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (areaPolydiscChart a) y v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (areaPolydiscChart a) y w) := by
  rw [areaPolydiscChart_source] at hy
  have hy₁ : y.1 ∈ (OnePoint.areaDiscChart a).source := by
    rw [OnePoint.areaDiscChart_source]
    exact hy.1
  have hy₂ : y.2 ∈ (OnePoint.areaDiscChart a).source := by
    rw [OnePoint.areaDiscChart_source]
    exact hy.2
  -- The chart is the product map of its two factors, so its derivative acts componentwise.
  have hmap : ⇑(areaPolydiscChart a) =
      Prod.map (OnePoint.areaDiscChart a) (OnePoint.areaDiscChart a) :=
    funext areaPolydiscChart_apply
  have hd₁ := (OnePoint.areaDiscChart a).mdifferentiableAt (by simp) hy₁
  have hd₂ := (OnePoint.areaDiscChart a).mdifferentiableAt (by simp) hy₂
  rw [hmap, mfderiv_prodMap hd₁ hd₂, SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply]
  -- The standard form of `ℂ × ℂ` is the sum of the standard forms of the two components.
  exact congrArg₂ (· + ·)
    (OnePoint.eval₂_smul_fubiniStudyForm_eq_mvfderiv_areaDiscChart ha y.1 hy₁ _ _)
    (OnePoint.eval₂_smul_fubiniStudyForm_eq_mvfderiv_areaDiscChart ha y.2 hy₂ _ _)

/-- The product form `a • ω_FS ⊕ a • ω_FS` on `S²(a) × S²(a)` is symplectic for `a ≠ 0`. -/
theorem isSymplectic_prod_smul_fubiniStudyForm (ha : a ≠ 0) :
    ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).IsSymplectic :=
  (OnePoint.isSymplectic_fubiniStudyForm.smul a ha).prod
    (OnePoint.isSymplectic_fubiniStudyForm.smul a ha)

/-- For `ρ < √(a / π)`, the points of `S²(a) × S²(a)` with polydisc coordinate of norm at most `ρ`
form the image of the closed polydisc of radius `ρ` under the inverse of the polydisc chart, a
compact set. -/
private theorem isCompact_setOf_mem_source_and_norm_le {ρ : ℝ} (hρ : ρ < √(a / Real.pi)) :
    IsCompact {y | y ∈ (areaPolydiscChart a).source ∧ ‖areaPolydiscChart a y‖ ≤ ρ} := by
  have hsub : closedBall (0 : ℂ × ℂ) ρ ⊆ (areaPolydiscChart a).target := fun z hz ↦ by
    have hz' := (mem_closedBall_zero_iff.1 hz).trans_lt hρ
    exact (mem_areaPolydiscChart_target
      (Real.pos_of_lt_sqrt_div Real.pi_pos (norm_nonneg z) hz')).2 hz'
  have h := (areaPolydiscChart a).toPartialEquiv.symm_image_eq_source_inter_preimage hsub
  have hK : IsCompact ((areaPolydiscChart a).source ∩ areaPolydiscChart a ⁻¹' closedBall 0 ρ) := by
    rw [← h]
    exact (isCompact_closedBall 0 ρ).image_of_continuousOn
      ((areaPolydiscChart a).symm.contMDiffOn.continuousOn.mono hsub)
  convert hK using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]

/-- The points of `S²(a) × S²(a)` outside the source of the polydisc chart or with polydisc
coordinate of norm at least `ρ` form a compact set: its complement is open. This set is
`(U × S²) ∪ (S² × U)`, where `U` is the set of points of the sphere outside the source of the disc
chart or with disc coordinate of norm at least `ρ`. -/
theorem isCompact_setOf_imp_le_norm_areaPolydiscChart (ρ : ℝ) :
    IsCompact {y | y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖} := by
  have ho : IsOpen ((areaPolydiscChart a).source ∩
      areaPolydiscChart a ⁻¹' {z : ℂ × ℂ | ‖z‖ < ρ}) :=
    (areaPolydiscChart a).contMDiffOn.continuousOn.isOpen_inter_preimage
      (areaPolydiscChart a).open_source (isOpen_lt continuous_norm continuous_const)
  have heq : {y | y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖} =
      ((areaPolydiscChart a).source ∩ areaPolydiscChart a ⁻¹' {z : ℂ × ℂ | ‖z‖ < ρ})ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_lt]
  exact (heq ▸ ho.isClosed_compl).isCompact

/-- **Neighbourhoods of the spheres at infinity in polydisc coordinates.** For `a > 0`, a property
holding near the two spheres `{∞} × S²` and `S² × {∞}` at infinity of `S²(a) × S²(a)` holds at the
points with polydisc coordinate of norm greater than some `s < √(a / π)`. -/
theorem exists_lt_forall_areaPolydiscChart_symm (ha : 0 < a)
    {q : OnePoint ℂ × OnePoint ℂ → Prop}
    (hq : ∀ᶠ y in 𝓝ˢ ({OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty}), q y) :
    ∃ s < √(a / Real.pi), ∀ z : ℂ × ℂ, s < ‖z‖ → ‖z‖ < √(a / Real.pi) →
      q ((areaPolydiscChart a).symm z) := by
  rw [← compl_areaPolydiscChart_source (a := a)] at hq
  obtain ⟨O, hO, hOc, hOq⟩ := mem_nhdsSet_iff_exists.1 hq
  have hOs : Oᶜ ⊆ (areaPolydiscChart a).source := compl_subset_comm.1 hOc
  have hK : IsCompact (areaPolydiscChart a '' Oᶜ) :=
    hO.isClosed_compl.isCompact.image_of_continuousOn
      ((areaPolydiscChart a).contMDiffOn.continuousOn.mono hOs)
  obtain ⟨s, hsA, hs⟩ := exists_lt_subset_ball hK.isClosed (x := (0 : ℂ × ℂ))
    (r := √(a / Real.pi)) (by
      rw [← areaPolydiscChart_target ha]
      exact image_subset_iff.2 fun y hy ↦ (areaPolydiscChart a).map_source (hOs hy))
  refine ⟨s, hsA, fun z hz hzA ↦ hOq (by_contra fun h ↦ ?_)⟩
  have hzs := mem_ball_zero_iff.1 (hs (mem_image_of_mem _ h))
  have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm z) = z :=
    (areaPolydiscChart a).right_inv ((mem_areaPolydiscChart_target ha).2 hzA)
  rw [hinv] at hzs
  exact hzs.not_gt hz

/-- **The cap `S²(a) × S²(a)` minus the closed polydisc of radius `r`**: the points outside the
source of the polydisc chart, which form the two spheres `{∞} × S²` and `S² × {∞}`, together with
the points whose polydisc coordinate has norm greater than `r`. It is open when `r < √(a / π)`,
the closed polydisc of radius `r` then being a compact subset of the target of the chart. -/
def polydiscCap {r : ℝ} (hr : r < √(a / Real.pi)) : Opens (OnePoint ℂ × OnePoint ℂ) where
  carrier := {y | y ∈ (areaPolydiscChart a).source → r < ‖areaPolydiscChart a y‖}
  is_open' := by
    convert (isCompact_setOf_mem_source_and_norm_le hr).isClosed.isOpen_compl using 1
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, not_le]

/-- A point lies in the cap exactly when it is outside the source of the polydisc chart or its
polydisc coordinate has norm greater than `r`. -/
@[simp]
theorem mem_polydiscCap {r : ℝ} (hr : r < √(a / Real.pi)) {y : OnePoint ℂ × OnePoint ℂ} :
    y ∈ polydiscCap hr ↔ (y ∈ (areaPolydiscChart a).source → r < ‖areaPolydiscChart a y‖) :=
  Iff.rfl

/-- The two spheres `{∞} × S²` and `S² × {∞}` at infinity lie in the cap. -/
theorem mem_polydiscCap_of_notMem_source {r : ℝ} (hr : r < √(a / Real.pi))
    {y : OnePoint ℂ × OnePoint ℂ} (hy : y ∉ (areaPolydiscChart a).source) :
    y ∈ polydiscCap hr :=
  fun h ↦ (hy h).elim

/-- The cap is nonempty: it contains the point `(∞, ∞)`. -/
instance {r : ℝ} (hr : r < √(a / Real.pi)) : Nonempty (polydiscCap hr) :=
  ⟨⟨(OnePoint.infty, OnePoint.infty), mem_polydiscCap_of_notMem_source hr fun h ↦ by
    rw [areaPolydiscChart_source] at h
    exact h.1 rfl⟩⟩

/-! ### Leaves of `S²(a) × S²(a)` in the cap -/

/-- Let `p` be an upward closed condition on norms. If `w` is outside the source of the disc chart
or its disc coordinate has norm satisfying `p`, then every point of the horizontal leaf `S² × {w}`
is outside the source of the polydisc chart or its polydisc coordinate has norm satisfying `p`. -/
theorem prodMk_imp_norm_areaPolydiscChart_of_snd {p : ℝ → Prop} (hp : Monotone p)
    {w : OnePoint ℂ}
    (hw : w ∈ (OnePoint.areaDiscChart a).source → p ‖OnePoint.areaDiscChart a w‖)
    (z : OnePoint ℂ) :
    (z, w) ∈ (areaPolydiscChart a).source → p ‖areaPolydiscChart a (z, w)‖ := fun h ↦
  hp (areaPolydiscChart_apply (z, w) ▸
    norm_snd_le (OnePoint.areaDiscChart a z, OnePoint.areaDiscChart a w))
    (hw (mem_areaPolydiscChart_source_iff.1 h).2)

/-- Let `p` be an upward closed condition on norms. If `w` is outside the source of the disc chart
or its disc coordinate has norm satisfying `p`, then every point of the vertical leaf `{w} × S²`
is outside the source of the polydisc chart or its polydisc coordinate has norm satisfying `p`. -/
theorem prodMk_imp_norm_areaPolydiscChart_of_fst {p : ℝ → Prop} (hp : Monotone p)
    {w : OnePoint ℂ}
    (hw : w ∈ (OnePoint.areaDiscChart a).source → p ‖OnePoint.areaDiscChart a w‖)
    (z : OnePoint ℂ) :
    (w, z) ∈ (areaPolydiscChart a).source → p ‖areaPolydiscChart a (w, z)‖ := fun h ↦
  hp (areaPolydiscChart_apply (w, z) ▸
    norm_fst_le (OnePoint.areaDiscChart a w, OnePoint.areaDiscChart a z))
    (hw (mem_areaPolydiscChart_source_iff.1 h).1)

variable {r : ℝ} (hr : r < √(a / Real.pi)) {w : OnePoint ℂ}
  (hw : w ∈ (OnePoint.areaDiscChart a).source → r < ‖OnePoint.areaDiscChart a w‖)

include hw in
/-- **The horizontal leaves near infinity lie in the cap**: if `w` is outside the closed disc of
radius `r` of the disc chart, the leaf `S² × {w}` lies in the cap. -/
theorem prodMk_mem_polydiscCap_of_snd (z : OnePoint ℂ) : (z, w) ∈ polydiscCap hr :=
  (mem_polydiscCap hr).2 <|
    prodMk_imp_norm_areaPolydiscChart_of_snd (fun _ _ h hs ↦ hs.trans_le h) hw z

include hw in
/-- **The vertical leaves near infinity lie in the cap**: if `w` is outside the closed disc of
radius `r` of the disc chart, the leaf `{w} × S²` lies in the cap. -/
theorem prodMk_mem_polydiscCap_of_fst (z : OnePoint ℂ) : (w, z) ∈ polydiscCap hr :=
  (mem_polydiscCap hr).2 <|
    prodMk_imp_norm_areaPolydiscChart_of_fst (fun _ _ h hs ↦ hs.trans_le h) hw z

end Cap

/-! ### Standard ends -/

section StandardEnd

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ModelProd ℂ ℂ) X]

/-- **`φ` is a standard end of `X`**: the part of `X` outside the target of `φ` is compact, so the
image of `φ` is a neighbourhood of infinity of `X`, and `φ` and its inverse send points near
infinity to points near infinity. The last two conditions exclude the inverse stereographic chart
`ℂ × ℂ → S⁴`, which sends infinity to the north pole, and a radial diffeomorphism of `ℂ × ℂ` minus
a closed ball onto itself exchanging the sphere with infinity. The source of `φ` need not contain a
neighbourhood of infinity of `ℂ × ℂ`: the constructions on a standard end assume separately that
`φ` is defined at every point of norm greater than some radius. -/
structure IsStandardEnd
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞) :
    Prop where
  /-- The part of `X` outside the end is compact. -/
  isCompact_compl_target : IsCompact φ.targetᶜ
  /-- `φ` sends infinity to infinity. -/
  tendsto_cocompact : Tendsto φ (cocompact (ℂ × ℂ)) (cocompact X)
  /-- The inverse of `φ` sends infinity to infinity. -/
  tendsto_symm_cocompact : Tendsto φ.symm (cocompact X) (cocompact (ℂ × ℂ))

/-- The identity of `ℂ × ℂ` is a standard end. -/
theorem isStandardEnd_refl :
    IsStandardEnd (Diffeomorph.refl (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) ∞).toPartialDiffeomorph where
  isCompact_compl_target := by simp
  tendsto_cocompact := by simpa [Diffeomorph.coe_toPartialDiffeomorph] using tendsto_id
  tendsto_symm_cocompact := by simpa [Diffeomorph.coe_toPartialDiffeomorph] using tendsto_id

variable {φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞}

namespace IsStandardEnd

/-- **The part of a standard end beyond a radius is closed.** If `φ` is defined at every point of
norm at least `R`, the image under `φ` of `{‖z‖ ≥ R}` is closed in `X`: since `φ` sends infinity
to infinity, near any point of `X` only a compact part of `{‖z‖ ≥ R}` is seen. -/
theorem isClosed_image [T2Space X] (hφ : IsStandardEnd φ) {R : ℝ}
    (hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source) : IsClosed (φ '' {z | R ≤ ‖z‖}) := by
  have : LocallyCompactSpace (ModelProd ℂ ℂ) := inferInstanceAs (LocallyCompactSpace (ℂ × ℂ))
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ModelProd ℂ ℂ) X
  -- Restricted to the closed set `{‖z‖ ≥ R}`, `φ` is continuous and sends infinity to infinity, so
  -- it is a proper map, and its range is closed.
  have hA : IsClosed {z : ℂ × ℂ | R ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hP : IsProperMap ({z : ℂ × ℂ | R ≤ ‖z‖}.domRestrict φ) :=
    isProperMap_iff_tendsto_cocompact.2
      ⟨(φ.contMDiffOn.continuousOn.mono (t := {z | R ≤ ‖z‖}) hR).domRestrict,
        hφ.tendsto_cocompact.comp hA.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩
  simpa only [range_domRestrict] using hP.isClosed_range

/-- **The core of `X` below radius `R`**: the points of `X` which are not of the form `φ z` with
`‖z‖ ≥ R`, that is, the points outside the end together with the points of the end whose
coordinate has norm less than `R`. It is open when `φ` is defined at every point of norm at least
`R` (`TauCeti.IsStandardEnd.isClosed_image`). -/
def core [T2Space X] (hφ : IsStandardEnd φ) {R : ℝ}
    (hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source) : Opens X where
  carrier := {x | x ∈ φ.target → ‖φ.symm x‖ < R}
  is_open' := by
    convert (hφ.isClosed_image hR).isOpen_compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
    refine ⟨fun h z hz hzx ↦ ?_, fun h hx ↦ lt_of_not_ge fun hle ↦
      h _ hle (φ.right_inv hx)⟩
    subst hzx
    have hinv : φ.symm (φ z) = z := φ.left_inv (hR z hz)
    have := h (φ.map_source (hR z hz))
    rw [hinv] at this
    exact (lt_irrefl _ (this.trans_le hz)).elim

variable [T2Space X] (hφ : IsStandardEnd φ)

/-- A point lies in the core exactly when it is outside the end or its coordinate has norm less
than `R`. -/
@[simp]
theorem mem_core {R : ℝ} {hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source} {x : X} :
    x ∈ hφ.core hR ↔ (x ∈ φ.target → ‖φ.symm x‖ < R) :=
  Iff.rfl

/-- A point `φ z` of the end lies in the core exactly when `‖z‖ < R`. -/
theorem apply_mem_core_iff {R : ℝ} {hR : ∀ z : ℂ × ℂ, R ≤ ‖z‖ → z ∈ φ.source} {z : ℂ × ℂ}
    (hz : z ∈ φ.source) : φ z ∈ hφ.core hR ↔ ‖z‖ < R := by
  have hinv : φ.symm (φ z) = z := φ.left_inv hz
  rw [mem_core, hinv]
  exact ⟨fun h ↦ h (φ.map_source hz), fun h _ ↦ h⟩

omit [T2Space X] in
include hφ in
/-- The points of `X` outside the end or with coordinate of norm at most `ρ` form a compact set: it
is closed, and lies in the compact complement of the end together with a compact set outside which
`φ⁻¹` has norm greater than `ρ`. -/
private theorem isCompact_setOf_imp_norm_symm_le (ρ : ℝ) :
    IsCompact {x | x ∈ φ.target → ‖φ.symm x‖ ≤ ρ} := by
  have ho : IsOpen (φ.target ∩ φ.symm ⁻¹' {z : ℂ × ℂ | ρ < ‖z‖}) :=
    φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_target
      (isOpen_lt continuous_const continuous_norm)
  have heq : {x | x ∈ φ.target → ‖φ.symm x‖ ≤ ρ} =
      (φ.target ∩ φ.symm ⁻¹' {z : ℂ × ℂ | ρ < ‖z‖})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_lt]
  obtain ⟨L, hL, hLs⟩ := mem_cocompact.1 (hφ.tendsto_symm_cocompact
    (isCompact_closedBall (0 : ℂ × ℂ) ρ).compl_mem_cocompact)
  refine (hφ.isCompact_compl_target.union hL).of_isClosed_subset
    (heq ▸ ho.isClosed_compl) fun x hx ↦ ?_
  by_cases hxt : x ∈ φ.target
  · exact Or.inr (by_contra fun h ↦ hLs h (mem_closedBall_zero_iff.2 (hx hxt)))
  · exact Or.inl hxt

/-! ### The gluing map -/

variable {r R a : ℝ} (hr : ∀ z : ℂ × ℂ, r < ‖z‖ → z ∈ φ.source) (hR₀ : 0 < R) (hrR : r < R)
  (hRa : R < √(a / Real.pi))

include hR₀ in
/-- The core of `X` below radius `R > 0` is nonempty: it contains points `φ z` with
`r < ‖z‖ < R`. -/
theorem nonempty_core :
    Nonempty (hφ.core fun z hz ↦ hr z (hrR.trans_le hz)) := by
  -- The point `φ (s, 0)`, with `max r 0 < s < R`.
  obtain ⟨s, hrs, hsR⟩ := exists_between (max_lt hrR hR₀)
  have hs₀ : 0 ≤ s := (le_max_right r 0).trans hrs.le
  have hs : ‖((s : ℂ), (0 : ℂ))‖ = s := by simp [Prod.norm_def, abs_of_nonneg hs₀, hs₀]
  have hsrc : ((s : ℂ), (0 : ℂ)) ∈ φ.source :=
    hr _ (by rw [hs]; exact (le_max_left r 0).trans_lt hrs)
  exact ⟨⟨φ (s, 0), (hφ.apply_mem_core_iff hsrc).2 (by rwa [hs])⟩⟩

include hR₀ in
/-- **The gluing map** from the cap of `S²(a) × S²(a)` outside the closed polydisc of radius `r` to
the core of `X` below radius `R`: the point of the cap with polydisc coordinate `z` goes to `φ z`.
It is defined on the annulus `r < ‖z‖ < R` (`TauCeti.IsStandardEnd.mem_capGlueMap_source`). -/
def capGlueMap :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (polydiscCap (hrR.trans hRa)) (hφ.core fun z hz ↦ hr z (hrR.trans_le hz)) ∞ :=
  ((PartialDiffeomorph.subtypeVal _ ∞ _ inferInstance).trans
    ((areaPolydiscChart a).trans φ)).trans
      (PartialDiffeomorph.subtypeVal _ ∞ _ (nonempty_core hφ hr hR₀ hrR)).symm

/-- **The overlap is the annulus `r < ‖z‖ < R`.** A point of the cap lies in the source of the
gluing map exactly when it lies in the source of the polydisc chart and its polydisc coordinate has
norm less than `R`; its norm is then greater than `r`, the point being in the cap. -/
@[simp]
theorem mem_capGlueMap_source {y : polydiscCap (hrR.trans hRa)} :
    y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source ↔
      (y : OnePoint ℂ × OnePoint ℂ) ∈ (areaPolydiscChart a).source ∧
        ‖areaPolydiscChart a y‖ < R := by
  simp only [capGlueMap, PartialDiffeomorph.trans_source, PartialDiffeomorph.coe_trans,
    PartialDiffeomorph.coe_subtypeVal, PartialDiffeomorph.subtypeVal_source,
    PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
    PartialDiffeomorph.subtypeVal_target, Function.comp_apply, mem_inter_iff, mem_preimage,
    mem_univ, true_and, SetLike.mem_coe]
  refine ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, (hφ.apply_mem_core_iff h₂).1 h₃⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have h₂' : areaPolydiscChart a y ∈ φ.source := hr _ (y.property h₁)
  exact ⟨⟨h₁, h₂'⟩, (hφ.apply_mem_core_iff h₂').2 h₂⟩

/-- The gluing map sends the point with polydisc coordinate `z` to `φ z`. -/
theorem coe_capGlueMap_apply {y : polydiscCap (hrR.trans hRa)}
    (hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source) :
    (hφ.capGlueMap hr hR₀ hrR hRa y : X) = φ (areaPolydiscChart a y) := by
  obtain ⟨h₁, h₂⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
  have hmem : φ (areaPolydiscChart a y) ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz) :=
    (hφ.apply_mem_core_iff (hr _ (y.property h₁))).2 h₂
  simp only [capGlueMap, PartialDiffeomorph.coe_trans, Function.comp_apply,
    PartialDiffeomorph.coe_subtypeVal, PartialDiffeomorph.symm_toPartialEquiv]
  rw [PartialDiffeomorph.subtypeVal_symm_apply _ _ hmem]

/-- **The gluing map has closed graph.** It extends continuously to the points of the cap with
polydisc coordinate of norm at most `R`, by `z ↦ φ z`, and the points of norm exactly `R` go
outside the core. Hence the capped manifold is Hausdorff. -/
theorem isClosed_graphOn_capGlueMap :
    IsClosed ((hφ.capGlueMap hr hR₀ hrR hRa).source.graphOn (hφ.capGlueMap hr hR₀ hrR hRa)) := by
  set F : Set (polydiscCap (hrR.trans hRa)) :=
    Subtype.val ⁻¹' {y | y ∈ (areaPolydiscChart a).source ∧ ‖areaPolydiscChart a y‖ ≤ R}
  have hF : IsClosed F :=
    (isCompact_setOf_mem_source_and_norm_le hRa).isClosed.preimage continuous_subtypeVal
  refine isClosed_graphOn_of_continuousOn (j := Subtype.val) continuous_subtypeVal
    Subtype.val_injective (c := fun y ↦ φ (areaPolydiscChart a y)) hF ?_ ?_ ?_ ?_
  · -- On `F` the extension is a composite of `φ`, the polydisc chart and the inclusion.
    refine φ.contMDiffOn.continuousOn.comp ((areaPolydiscChart a).contMDiffOn.continuousOn.comp
      continuous_subtypeVal.continuousOn fun y hy ↦ hy.1) fun y hy ↦ hr _ (y.property hy.1)
  · intro y hy
    obtain ⟨h₁, h₂⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
    exact ⟨h₁, h₂.le⟩
  · intro y hy
    exact (hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy).symm
  · rintro y ⟨⟨h₁, h₂⟩, hy⟩
    rw [Subtype.range_coe]
    -- The polydisc coordinate has norm exactly `R`, so `φ` of it is outside the core.
    have hR : ‖areaPolydiscChart a y‖ = R :=
      le_antisymm h₂ (not_lt.1 fun h ↦ hy ((hφ.mem_capGlueMap_source hr hR₀ hrR hRa).2 ⟨h₁, h⟩))
    rw [SetLike.mem_coe, hφ.apply_mem_core_iff (hr _ (y.property h₁)), hR]
    exact lt_irrefl R

/-- **The derivative of the gluing map** at a point of the overlap with polydisc coordinate `z` is
the derivative of `φ` at `z` after the derivative of the polydisc chart: near the point, the gluing
map is `φ` after the polydisc chart. -/
theorem mfderiv_capGlueMap_apply {y : polydiscCap (hrR.trans hRa)}
    (hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source)
    (v : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) y) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.capGlueMap hr hR₀ hrR hRa) y v =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ (areaPolydiscChart a y)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (areaPolydiscChart a) y v) := by
  obtain ⟨h₁, -⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
  have hκ := (areaPolydiscChart a).mdifferentiableAt (by simp) h₁
  have hφd := φ.mdifferentiableAt (by simp) (hr _ (y.property h₁))
  have hA : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      ((φ ∘ areaPolydiscChart a) ∘ Subtype.val) y :=
    (hφd.comp _ hκ).comp _ (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
  -- On the open source of the gluing map, it is `φ` after the polydisc chart.
  have hev : Subtype.val ∘ hφ.capGlueMap hr hR₀ hrR hRa =ᶠ[𝓝 y]
      (φ ∘ areaPolydiscChart a) ∘ Subtype.val :=
    Filter.eventuallyEq_of_mem ((hφ.capGlueMap hr hR₀ hrR hRa).open_source.mem_nhds hy)
      fun y' hy' ↦ hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy'
  rw [← Manifold.mfderiv_subtype_val_comp_apply,
    (hA.hasMFDerivAt.congr_of_eventuallyEq_abuse hev).mfderiv]
  refine (Manifold.mfderiv_comp_subtype_val_apply v).trans ?_
  rw [mfderiv_comp _ hφd hκ]
  -- `rw` cannot use this lemma: the tangent spaces of `ℂ × ℂ` and of the model space `ℂ × ℂ` are
  -- only definitionally equal.
  exact ContinuousLinearMap.comp_apply _ _ _

/-- **The gluing map is symplectic.** If `φ` pulls a two-form `σ` on `X` back to the standard form
of `ℂ × ℂ`, then on the overlap the gluing map pulls the restriction of `σ` to the core back to the
restriction of the product form `a • ω_FS ⊕ a • ω_FS` to the cap, which the polydisc chart also
pulls back from the standard form. -/
theorem mpullback_capGlueMap_apply [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X]
    {σ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X}
    (hσ : ∀ z ∈ φ.source, ∀ v w : ℂ × ℂ,
      σ.eval₂ (φ z) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z v)
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z w) =
        stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)
    {y : polydiscCap (hrR.trans hRa)} (hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source) :
    mpullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.capGlueMap hr hR₀ hrR hRa)
        (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val y =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm))).val y := by
  obtain ⟨h₁, -⟩ := (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, mpullback_apply_pair, SmoothForm.coe_mpullback_subtype_val_apply,
    SmoothForm.coe_mpullback_subtype_val_apply]
  refine (SmoothBundleForm.eval₂_apply σ _ _ _).symm.trans
    (Eq.trans ?_ (SmoothBundleForm.eval₂_apply
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm))
      (y : OnePoint ℂ × OnePoint ℂ) (v 0) (v 1)))
  rw [hφ.mfderiv_capGlueMap_apply hr hR₀ hrR hRa hy,
    hφ.mfderiv_capGlueMap_apply hr hR₀ hrR hRa hy]
  refine Eq.trans ?_
    (eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart ha h₁ (v 0) (v 1)).symm
  rw [hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy]
  exact hσ _ (hr _ (y.property h₁)) _ _

end IsStandardEnd

end StandardEnd

/-! ### The capped manifold -/

section Compactification

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ModelProd ℂ ℂ) X] [T2Space X]
  {φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞}
  (hφ : IsStandardEnd φ) {r R a : ℝ} (hr : ∀ z : ℂ × ℂ, r < ‖z‖ → z ∈ φ.source) (hR₀ : 0 < R)
  (hrR : r < R) (hRa : R < √(a / Real.pi))

namespace IsStandardEnd

/-- **The gluing relation in polydisc coordinates.** A point `x` of the core and a point `y` of the
cap have the same image in the capped manifold exactly when `y` lies in the source of the polydisc
chart and `x = φ z` for the polydisc coordinate `z` of `y`. -/
theorem glueInl_capGlueMap_eq_glueInr_iff {x : hφ.core fun z hz ↦ hr z (hrR.trans_le hz)}
    {y : polydiscCap (hrR.trans hRa)} :
    (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl x =
        (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr y ↔
      (y : OnePoint ℂ × OnePoint ℂ) ∈ (areaPolydiscChart a).source ∧
        φ (areaPolydiscChart a y) = x := by
  rw [glueInl_eq_glueInr_iff, PartialDiffeomorph.toOpenPartialHomeomorph_source,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  refine ⟨fun ⟨hy, hyx⟩ ↦ ⟨((hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hy).1, ?_⟩,
    fun ⟨hys, hyx⟩ ↦ ?_⟩
  · rw [← hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy, hyx]
  · have hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source :=
      (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).2
        ⟨hys, (hφ.apply_mem_core_iff (hr _ (y.property hys))).1 (hyx ▸ x.property)⟩
    exact ⟨hy, Subtype.ext ((hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy).trans hyx)⟩

/-- A point `x = φ z` of the core with `‖z‖ > ρ`, for some `ρ > r`, is identified with the point of
the cap with polydisc coordinate `z`, whose norm is at least `ρ`. -/
private theorem exists_glueInr_eq_glueInl {ρ : ℝ} (hrρ : r < ρ)
    {x : hφ.core fun z hz ↦ hr z (hrR.trans_le hz)} (hxt : (x : X) ∈ φ.target)
    (hρz : ρ < ‖φ.symm x‖) :
    ∃ y : polydiscCap (hrR.trans hRa),
      ((y : OnePoint ℂ × OnePoint ℂ) ∈ (areaPolydiscChart a).source →
        ρ ≤ ‖areaPolydiscChart a y‖) ∧
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr y =
        (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl x := by
  have hzR : ‖φ.symm x‖ < R := x.property hxt
  have hzt : φ.symm x ∈ (areaPolydiscChart a).target :=
    (mem_areaPolydiscChart_target (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa)).2
      (hzR.trans hRa)
  have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm (φ.symm x)) = φ.symm x :=
    (areaPolydiscChart a).right_inv hzt
  let y : polydiscCap (hrR.trans hRa) :=
    ⟨(areaPolydiscChart a).symm (φ.symm x), fun _ ↦ by rw [hinv]; exact hrρ.trans hρz⟩
  exact ⟨y, fun _ ↦ by rw [hinv]; exact hρz.le,
    ((hφ.glueInl_capGlueMap_eq_glueInr_iff hr hR₀ hrR hRa).2
      ⟨(areaPolydiscChart a).map_target hzt, by rw [hinv]; exact φ.right_inv hxt⟩).symm⟩

/-- A point of the cap with polydisc coordinate `z`, `‖z‖ < ρ` for some `ρ < R`, is identified with
the point `φ z` of the core. -/
private theorem exists_glueInl_eq_glueInr {ρ : ℝ} (hρR : ρ < R)
    {y : polydiscCap (hrR.trans hRa)} (hys : (y : OnePoint ℂ × OnePoint ℂ) ∈
      (areaPolydiscChart a).source) (hρz : ‖areaPolydiscChart a y‖ < ρ) :
    ∃ x : hφ.core fun z hz ↦ hr z (hrR.trans_le hz),
      ((x : X) ∈ φ.target → ‖φ.symm x‖ ≤ ρ) ∧
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl x =
        (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr y := by
  have hy : y ∈ (hφ.capGlueMap hr hR₀ hrR hRa).source :=
    (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).2 ⟨hys, hρz.trans hρR⟩
  refine ⟨hφ.capGlueMap hr hR₀ hrR hRa y, fun _ ↦ ?_,
    glueInl_apply_eq_glueInr (by rwa [PartialDiffeomorph.toOpenPartialHomeomorph_source])⟩
  have hinv : φ.symm (φ (areaPolydiscChart a y)) = areaPolydiscChart a y :=
    φ.left_inv (hr _ (y.property hys))
  rw [hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hy, hinv]
  exact hρz.le

/-- **The capped manifold is covered by two compact pieces**: for `r < ρ < R`, the points of the
core whose coordinate has norm at most `ρ`, and the points of the cap whose polydisc coordinate has
norm at least `ρ`. Every other point of the core is identified with a point of the cap whose
polydisc coordinate has norm in `(ρ, R)`, and every other point of the cap with a point of the core
whose coordinate has norm in `(r, ρ)`. -/
theorem exists_isCompact_union_eq_univ :
    ∃ (K : Set (hφ.core fun z hz ↦ hr z (hrR.trans_le hz)))
      (L : Set (polydiscCap (hrR.trans hRa))), IsCompact K ∧ IsCompact L ∧
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl '' K ∪
        (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr '' L = univ := by
  obtain ⟨ρ, hrρ, hρR⟩ := exists_between hrR
  set K' : Set X := {x | x ∈ φ.target → ‖φ.symm x‖ ≤ ρ}
  set L' : Set (OnePoint ℂ × OnePoint ℂ) :=
    {y | y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖}
  refine ⟨Subtype.val ⁻¹' K', Subtype.val ⁻¹' L',
    Topology.IsInducing.subtypeVal.isCompact_preimage' (hφ.isCompact_setOf_imp_norm_symm_le ρ) ?_,
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_setOf_imp_le_norm_areaPolydiscChart ρ) ?_,
    eq_univ_of_forall fun p ↦ ?_⟩
  · rw [Subtype.range_coe]
    exact fun x hx hxt ↦ (hx hxt).trans_lt hρR
  · rw [Subtype.range_coe]
    exact fun y hy hys ↦ hrρ.trans_le (hy hys)
  rcases exists_glueInl_eq_or_exists_glueInr_eq
    (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · by_cases hx : (x : X) ∈ K'
    · exact Or.inl ⟨x, hx, rfl⟩
    simp only [K', mem_ofPred_eq, not_imp, not_le] at hx
    obtain ⟨y, hy, hyx⟩ := hφ.exists_glueInr_eq_glueInl hr hR₀ hrR hRa hrρ hx.1 hx.2
    exact Or.inr ⟨y, hy, hyx⟩
  · by_cases hy : (y : OnePoint ℂ × OnePoint ℂ) ∈ L'
    · exact Or.inr ⟨y, hy, rfl⟩
    simp only [L', mem_ofPred_eq, not_imp, not_le] at hy
    obtain ⟨x, hx, hxy⟩ := hφ.exists_glueInl_eq_glueInr hr hR₀ hrR hRa hρR hy.1 hy.2
    exact Or.inl ⟨x, hx, hxy⟩

/-- **The capped manifold `X′`**: the core of `X` below radius `R` and the cap of `S²(a) × S²(a)`
outside the closed polydisc of radius `r`, glued along the annulus `r < ‖z‖ < R` by identifying the
point of the cap with polydisc coordinate `z` with `φ z`. It is a compact Hausdorff smooth manifold
modelled on `ℂ × ℂ`, containing the core of `X` and the two spheres `{∞} × S²` and `S² × {∞}`. -/
abbrev CapCompactification : Type :=
  (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueData.toGlueData.glued

/-- The atlas of the capped manifold, glued from the atlases of the core and of the cap. -/
instance : ChartedSpace (ModelProd ℂ ℂ) (hφ.CapCompactification hr hR₀ hrR hRa) :=
  (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueData.chartedSpace (ModelProd ℂ ℂ)

/-- **The capped manifold is a smooth manifold**, glued from the core and the cap along the
partial diffeomorphism `TauCeti.IsStandardEnd.capGlueMap`. -/
instance [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X] :
    IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (hφ.CapCompactification hr hR₀ hrR hRa) :=
  (hφ.capGlueMap hr hR₀ hrR hRa).isManifold_glueData

/-- **The capped manifold is Hausdorff**, since the gluing map has closed graph
(`TauCeti.IsStandardEnd.isClosed_graphOn_capGlueMap`). -/
instance : T2Space (hφ.CapCompactification hr hR₀ hrR hRa) :=
  t2Space_glueData (hφ.isClosed_graphOn_capGlueMap hr hR₀ hrR hRa)

/-- **The capped manifold is compact**, being covered by two compact pieces
(`TauCeti.IsStandardEnd.exists_isCompact_union_eq_univ`). -/
instance : CompactSpace (hφ.CapCompactification hr hR₀ hrR hRa) := by
  obtain ⟨K, L, hK, hL, h⟩ := hφ.exists_isCompact_union_eq_univ hr hR₀ hrR hRa
  exact ⟨h ▸ (hK.image (glueInl _).continuous).union (hL.image (glueInr _).continuous)⟩

variable [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X] {σ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X}
  (hσ : ∀ z ∈ φ.source, ∀ v w : ℂ × ℂ,
    σ.eval₂ (φ z) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z w) =
      stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)

/-- **The two-form of the capped manifold**: if `φ` pulls the two-form `σ` on `X` back to the
standard form of `ℂ × ℂ`, the restriction of `σ` to the core and the restriction of the product form
`a • ω_FS ⊕ a • ω_FS` to the cap agree on the overlap
(`TauCeti.IsStandardEnd.mpullback_capGlueMap_apply`), and glue to a smooth two-form on the capped
manifold. -/
def capCompactificationForm :
    SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.CapCompactification hr hR₀ hrR hRa) :=
  (hφ.capGlueMap hr hR₀ hrR hRa).glueForm
    (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInl
    (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInr
    (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
    (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)))
    fun _ hy ↦ hφ.mpullback_capGlueMap_apply hr hR₀ hrR hRa hσ hy

/-- On the core of `X`, the two-form of the capped manifold is `σ`. -/
@[simp]
theorem mpullback_glueInl_capCompactificationForm :
    SmoothForm.mpullback (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl
        (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInl.contMDiff
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ :=
  PartialDiffeomorph.mpullback_glueInl_glueForm

/-- On the cap, the two-form of the capped manifold is the product form `a • ω_FS ⊕ a • ω_FS`. -/
@[simp]
theorem mpullback_glueInr_capCompactificationForm :
    SmoothForm.mpullback (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr
        (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInr.contMDiff
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)) :=
  PartialDiffeomorph.mpullback_glueInr_glueForm

/-- The two-form of the capped manifold is nondegenerate when `σ` is, the product form of
`S²(a) × S²(a)` being nondegenerate. -/
theorem isNondegenerate_capCompactificationForm (hσn : σ.IsNondegenerate) :
    (hφ.capCompactificationForm hr hR₀ hrR hRa hσ).IsNondegenerate :=
  PartialDiffeomorph.isNondegenerate_glueForm_iff.2
    ⟨hσn.mpullback_subtype_val _,
      (isSymplectic_prod_smul_fubiniStudyForm (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le
        hRa).ne').isNondegenerate.mpullback_subtype_val _⟩

/-- **The capped manifold is symplectic**: if `σ` is symplectic, so is the glued two-form, the
product form of `S²(a) × S²(a)` being symplectic. -/
theorem isSymplectic_capCompactificationForm (hσs : σ.IsSymplectic) :
    (hφ.capCompactificationForm hr hR₀ hrR hRa hσ).IsSymplectic :=
  PartialDiffeomorph.isSymplectic_glueForm_iff.2
    ⟨hσs.mpullback_subtype_val _,
      (isSymplectic_prod_smul_fubiniStudyForm
        (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa).ne').mpullback_subtype_val _⟩

end IsStandardEnd

end Compactification

end TauCeti
