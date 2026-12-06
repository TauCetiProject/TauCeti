/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Annulus
public import TauCeti.Geometry.Manifold.Morse.Cell.Comparison
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Changing the width of Morse attaching maps and cell attachments

For one normalized Morse chart, the attaching maps at widths `0 ≤ ε₀ ≤ ε₁` are
homotopic after including the lower sublevel `{f ≤ c - ε₁}` in `{f ≤ c - ε₀}`.
The homotopy is the actual negative-coordinate annulus between the two spheres.
Only the larger negative-coordinate disc needs to lie in the chart.

If `r` retracts `{f ≤ c - ε₀}` onto `{f ≤ c - ε₁}`, postcomposing this annulus
with `r` compares the larger attaching map with `r` composed with the smaller
one. For a smooth function on a boundaryless manifold, a compact critical-free
band supplies such a retraction and a homotopy fixing the lower sublevel.
These comparisons let one change the width before comparing two different
charts; they never require a chart to contain the other chart's larger disc.

## The handle-to-cell comparison at an admissible width

Let `f` be a smooth function and let `ψ i` be finitely many charts with pairwise disjoint sources,
in which `f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`. Write `M_a = {f ≤ a}`. The width `ε > 0` is
*admissible* when the band `f⁻¹[c - ε, c + ε]` is compact with its critical points in the charts,
and the target of each chart contains the closed negative-coordinate disc of radius `√ε`, so that
the characteristic maps `w ↦ ψ i⁻¹(√ε • (w, 0))` of the cells are defined. The comparison map
`Φ : M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}` from the cell attachment (`TauCeti.morseCellAttachment`,
`TauCeti.morseCellComparison`) is then a homotopy equivalence relative to the lower sublevel
`M_{c-ε}` (`TauCeti.exists_morseCellAttachment_homotopyEquiv`).

Milnor's cell attachment theorem `TauCeti.exists_morseCellAttachment_deformation` gives more, a
strong deformation retraction of `M_{c+ε}` onto the image of `Φ`, but it needs the closed ball of
radius `√(2ε)` in each target: its modified function lowers `f` on ellipsoids reaching the
negative coordinates of norm `√(2ε)`. Such a ball need not fit in any normal-form chart: if a
critical point on the level has positive index, the image of the ball contains points where
`f = c - 2ε`, which do not exist when `f > c - 2ε` everywhere. Admissibility is preserved
under shrinking `ε`, so the proof applies Milnor's theorem at a smaller width `εd²`, `0 < d < 1`,
for which the balls fit, and compares the two attachments.

* Retractions `R` of `M_{c+ε}` onto `M_{c+εd²}` and `r` of `M_{c-εd²}` onto `M_{c-ε}` across the
  two critical-free bands come from `TauCeti.exists_sublevelDeformation`.
* The width-change map `W : M_{c-εd²} ∪_{α'} ⨆ᵢ D^{k i} → M_{c-ε} ∪_α ⨆ᵢ D^{k i}` is `r` on the
  lower sublevel. On the `i`-th cell it scales the ball `‖x‖ ≤ 1/2` onto the cell at width `ε` and
  sends the annulus `1/2 ≤ ‖x‖ ≤ 1` to `r` of the negative-coordinate annulus between the radii
  `√ε` and `d√ε`, glued by `TauCeti.TopCat.discGlue`.
* The homotopy inverse is `g₀ = W ∘ g ∘ R`, for the left inverse `g` of the comparison map at width
  `εd²`. It is the identity on `M_{c-ε}`. On a cell, `g₀ ∘ Φ` traverses the annulus out and back;
  shrinking this excursion onto the boundary sphere and then unscaling the inner ball gives
  `g₀ ∘ Φ ≃ id`. A homotopy from `r` to the identity, applied to the annuli, followed by a
  straight-line homotopy of radial profiles, gives `Φ ∘ W ≃ Φ'`, whence
  `Φ ∘ g₀ ≃ Φ' ∘ g ∘ R ≃ R ≃ id`.

The homotopy inverse is what Milnor's comparison of the cells attached by two families of charts
(`TauCeti.exists_homotopicRel_morseCellReattachment_comp`) needs, so that comparison holds at
every admissible width.

## Main results

* `TauCeti.exists_morseAttachingMap_change_width`: a retraction across a compact critical-free band
  compares the attaching maps of one chart at two widths.
* `TauCeti.exists_morseCellAttachment_homotopyEquiv`: at an admissible width, the comparison map
  has a homotopy inverse which is the identity on the lower sublevel, with both composites
  homotopic to the identities relative to the lower sublevel.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2, Remark 3.3 and Lemma 3.6.
-/

public section

noncomputable section

universe u

open Set Metric Topology unitInterval
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

variable {M : Type u} [TopologicalSpace M] {n k : ℕ} {f : M → ℝ} {c ε₀ ε₁ : ℝ}
  (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)
  (h₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε₁)
  (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
  (hchart : ∀ y ∈ ψ.source,
    f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)

/-- The attaching maps of a single chart at ordered widths are homotopic in the
higher of their two lower sublevels. The homotopy runs radially from the smaller
sphere to the larger sphere. No regularity or compactness of the band is needed. -/
theorem homotopic_morseAttachingMap_comp_sublevelInclusion :
    let hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target :=
      TauCeti.closedBall_sqrt_inter_subset_of_le hε hdisc₁
    (ψ.morseAttachingMap hk h₀ hdisc₀ hchart).hom.Homotopic
      ((TauCeti.sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c)).comp
        (ψ.morseAttachingMap hk (h₀.trans hε) hdisc₁ hchart).hom) := by
  dsimp only
  by_cases h₁ : ε₁ = 0
  · have hzero : ε₀ = 0 := le_antisymm (h₁ ▸ hε) h₀
    refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl ?_⟩
    ext θ
    simp only [ContinuousMap.comp_apply, TauCeti.coe_sublevelInclusion_apply]
    rw [ψ.coe_morseAttachingMap_apply, ψ.coe_morseAttachingMap_apply, hzero, h₁]
  have h₁pos : 0 < ε₁ := lt_of_le_of_ne (h₀.trans hε) (Ne.symm h₁)
  let d : I := ⟨√ε₀ / √ε₁, div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    (div_le_one (Real.sqrt_pos.mpr h₁pos)).mpr (Real.sqrt_le_sqrt hε)⟩
  have hd : ε₁ * (d : ℝ) ^ 2 = ε₀ := by
    dsimp only [d]
    rw [div_pow, Real.sq_sqrt h₀, Real.sq_sqrt h₁pos.le]
    field_simp
  let γ := ψ.morseAnnulusMap hk (h₀.trans hε) hdisc₁ hchart d
  let H : C(I × TopCat.diskBoundary.{u} k, {x : M | f x ≤ c - ε₀}) :=
    (ContinuousMap.inclusion (by rw [hd])).comp γ
  refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro θ
    apply Subtype.ext
    simp only [H, ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply,
      ContinuousMap.inclusion_apply_coe, γ, coe_morseAnnulusMap_zero,
      morseCellMap_smul hk d.property.1, hd]
    exact (ψ.coe_morseAttachingMap_apply _ _ hk h₀ θ).symm
  · intro θ
    apply Subtype.ext
    simp only [H, ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply,
      ContinuousMap.inclusion_apply_coe, γ, coe_morseAnnulusMap_one,
      TauCeti.coe_sublevelInclusion_apply]

/-- Retracting the annulus compares the attaching maps at different widths in
the lower sublevel. This holds for every continuous retraction of the intervening
band, not just one obtained from a particular metric or flow. -/
theorem homotopic_morseAttachingMap_comp_retraction
    (r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}))
    (hr : ∀ x, r (TauCeti.sublevelInclusion f (c - ε₁) (c - ε₀)
      (sub_le_sub_left hε c) x) = x) :
    let hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target :=
      TauCeti.closedBall_sqrt_inter_subset_of_le hε hdisc₁
    (r.comp (ψ.morseAttachingMap hk h₀ hdisc₀ hchart).hom).Homotopic
      (ψ.morseAttachingMap hk (h₀.trans hε) hdisc₁ hchart).hom := by
  have H := (ContinuousMap.Homotopic.refl r).comp
    (ψ.homotopic_morseAttachingMap_comp_sublevelInclusion hk h₀ hε hdisc₁ hchart)
  convert H using 1
  ext θ
  simp only [ContinuousMap.comp_apply, hr]

end OpenPartialHomeomorph

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [T2Space M]
  {f : M → ℝ} {c ε₀ ε₁ : ℝ} {n k : ℕ}

/-- A compact critical-free band gives an actual strong deformation retraction
which compares a chart's attaching maps at two ordered widths. The homotopy of
attaching maps is in `{f ≤ c - ε₁}`, and the sublevel deformation fixes that entire
sublevel pointwise. Width zero and index zero are allowed. -/
theorem exists_morseAttachingMap_change_width (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)
    (h₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε₁)
    (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
    (hchart : ∀ y ∈ ψ.source,
      f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₁) (c - ε₀)))
    (hreg : ∀ x, c - ε₁ ≤ f x → f x ≤ c - ε₀ → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0) :
    let hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target :=
      closedBall_sqrt_inter_subset_of_le hε hdisc₁
    let j := sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c)
    ∃ r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}),
      (∀ x, r (j x) = x) ∧
      Nonempty ((j.comp r).HomotopyRel (ContinuousMap.id _) {x | f x.val ≤ c - ε₁}) ∧
      (r.comp (ψ.morseAttachingMap hk h₀ hdisc₀ hchart).hom).Homotopic
        (ψ.morseAttachingMap hk (h₀.trans hε) hdisc₁ hchart).hom := by
  obtain ⟨r, hr, hR⟩ := exists_sublevelDeformation hf (sub_le_sub_left hε c) hcompact hreg
  exact ⟨r, hr, hR, ψ.homotopic_morseAttachingMap_comp_retraction hk h₀ hε hdisc₁ hchart r hr⟩

end TauCeti

open Function CategoryTheory

namespace TauCeti

section WidthChange

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

omit [TopologicalSpace M] in
private theorem mul_sq_le (hε : 0 ≤ ε) (d : I) : ε * (d : ℝ) ^ 2 ≤ ε :=
  mul_le_of_le_one_right hε (pow_le_one₀ d.property.1 d.property.2)

omit [TopologicalSpace M] in
private theorem mul_sq_nonneg (hε : 0 ≤ ε) (d : I) : 0 ≤ ε * (d : ℝ) ^ 2 :=
  mul_nonneg hε (sq_nonneg _)

omit [TopologicalSpace M] in
private theorem add_mul_sq_le_add (hε : 0 ≤ ε) (d : I) : c + ε * (d : ℝ) ^ 2 ≤ c + ε := by
  linarith [mul_sq_le hε d]

omit [TopologicalSpace M] in
private theorem sub_mul_sq_le_add (hε : 0 ≤ ε) (d : I) : c - ε * (d : ℝ) ^ 2 ≤ c + ε := by
  nlinarith [mul_sq_nonneg hε d]

omit [TopologicalSpace M] in
private theorem sub_le_sub_mul_sq (hε : 0 ≤ ε) (d : I) : c - ε ≤ c - ε * (d : ℝ) ^ 2 :=
  sub_le_sub_left (mul_sq_le hε d) c

omit [TopologicalSpace M] in
/-- At time `t`, the self-map `w ↦ w / max (a + (1 - a) t) ‖w‖` of the disc. It scales the ball of
radius `a + (1 - a) t` onto the disc and pushes the rest radially onto the boundary sphere; at time
`1` it is the identity. -/
private def clampMap (m : ℕ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    C(I × TopCat.disk.{u} m, TopCat.disk.{u} m) :=
  ⟨fun q ↦ ULift.up ⟨(max (a + (1 - a) * q.1) ‖q.2.down.val‖)⁻¹ • q.2.down.val, by
    have hpos : 0 < max (a + (1 - a) * (q.1 : ℝ)) ‖q.2.down.val‖ :=
      lt_max_of_lt_left (by nlinarith [q.1.property.1])
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _⟩, by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    have hn : Continuous fun q : I × TopCat.disk.{u} m ↦ q.2.down.val := by fun_prop
    exact (((continuous_const.add (continuous_const.mul
      (continuous_subtypeVal.comp continuous_fst))).max (continuous_norm.comp hn)).inv₀
        fun q ↦ (lt_max_of_lt_left (add_pos_of_pos_of_nonneg ha
          (mul_nonneg (by linarith) q.1.property.1))).ne').smul hn⟩

omit [TopologicalSpace M] in
private theorem coe_clampMap_down (m : ℕ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (q : I × TopCat.disk.{u} m) :
    ((clampMap m ha ha₁ q).down : EuclideanSpace ℝ (Fin m)) =
      (max (a + (1 - a) * q.1) ‖q.2.down.val‖)⁻¹ • q.2.down.val :=
  (rfl)

omit [TopologicalSpace M] in
/-- At time `1` the clamp map is the identity. -/
private theorem clampMap_one (m : ℕ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (w : TopCat.disk.{u} m) : clampMap m ha ha₁ (1, w) = w := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_clampMap_down, Icc.coe_one, mul_one, add_sub_cancel,
    max_eq_left (mem_closedBall_zero_iff.1 w.down.property), inv_one, one_smul]

omit [TopologicalSpace M] in
/-- The clamp map fixes the boundary sphere. -/
private theorem clampMap_diskBoundaryInclusion (m : ℕ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (t : I)
    (θ : TopCat.diskBoundary.{u} m) :
    clampMap m ha ha₁ (t, TopCat.diskBoundaryInclusion m θ) = TopCat.diskBoundaryInclusion m θ := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_clampMap_down, TopCat.norm_diskBoundaryInclusion,
    max_eq_right (by nlinarith [t.property.1, t.property.2]), inv_one, one_smul]

omit [TopologicalSpace M] in
/-- Scaling by `ρ⁻¹` sends the closed ball of radius `ρ` onto the unit disc. -/
private def ballScale (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ, TopCat.disk.{u} m) :=
  ⟨fun v ↦ ULift.up ⟨ρ⁻¹ • v.val, by
    have h := mem_closedBall_zero_iff.1 v.property
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    calc ρ⁻¹ * ‖v.val‖ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hρ.le)
      _ = 1 := inv_mul_cancel₀ hρ.ne'⟩, by fun_prop⟩

omit [TopologicalSpace M] in
private theorem coe_ballScale_down (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (v : closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ) :
    ((ballScale m hρ v).down : EuclideanSpace ℝ (Fin m)) = ρ⁻¹ • v.val :=
  (rfl)


omit [TopologicalSpace M] in
/-- On the seam `‖x‖ = 1/2`, the two pieces of `TauCeti.profileMap` agree. -/
private theorem profileOuter_zero {m : ℕ} {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (p : PUnit.{u + 1})
    (θ : TopCat.diskBoundary.{u} m) :
    (⟨fun q : PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} m) ↦
        TopCat.annulusPoint hd₀ hd₁ (σ q.2.1) q.2.2, by fun_prop⟩ :
      C(PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} m), TopCat.disk.{u} m)) (p, 0, θ) =
      ((ballScale m (by norm_num : (0 : ℝ) < 2⁻¹)).comp ContinuousMap.snd)
        (p, ⟨(2⁻¹ : ℝ) • θ.down.val, TopCat.smul_diskBoundary_mem_closedBall (by norm_num) θ⟩) := by
  refine ULift.ext (Subtype.ext ?_)
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, symm_zero]
  rw [TopCat.coe_annulusPoint, coe_ballScale_down, Icc.coe_one, mul_one, add_sub_cancel,
    one_smul]
  exact (inv_smul_smul₀ (by norm_num : (2⁻¹ : ℝ) ≠ 0) _).symm

omit [TopologicalSpace M] in
/-- The radial profile of `Φ ∘ W` on a cell, as a self-map of the disc: the ball `‖x‖ ≤ 1/2` is
scaled by `2` onto the disc, and the point of the annulus `1/2 ≤ ‖x‖` with annulus coordinates
`(s, θ)` goes to `(d + (1 - d)(1 - s)) θ`. -/
private def profileMap (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    C(TopCat.disk.{u} m, TopCat.disk.{u} m) :=
  (TopCat.discGlue (by norm_num : (0 : ℝ) < 2⁻¹)
    ((ballScale m (by norm_num : (0 : ℝ) < 2⁻¹)).comp ContinuousMap.snd)
    ⟨fun q : PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} m) ↦
        TopCat.annulusPoint hd₀ hd₁ (σ q.2.1) q.2.2, by fun_prop⟩
    (profileOuter_zero hd₀ hd₁)).comp
    ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _))

omit [TopologicalSpace M] in
private theorem profileMap_of_norm_le (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {x : TopCat.disk.{u} m} (hx : ‖x.down.val‖ ≤ 2⁻¹) :
    profileMap m hd₀ hd₁ x =
      ballScale m (by norm_num : (0 : ℝ) < 2⁻¹) ⟨x.down.val, mem_closedBall_zero_iff.2 hx⟩ :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hx

omit [TopologicalSpace M] in
private theorem profileMap_of_le_norm (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {x : TopCat.disk.{u} m} (hx : 2⁻¹ ≤ ‖x.down.val‖) :
    profileMap m hd₀ hd₁ x =
      TopCat.annulusPoint hd₀ hd₁ (σ (TopCat.annulusParam 2⁻¹ x))
        (TopCat.annulusDir (by norm_num) ⟨x, hx⟩) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hx

omit [TopologicalSpace M] in
/-- The straight-line homotopy from `TauCeti.profileMap` to the scaling `x ↦ d x` of the disc. -/
private def profileHomotopy (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    C(I × TopCat.disk.{u} m, TopCat.disk.{u} m) :=
  ⟨fun q ↦ ULift.up ⟨(1 - (q.1 : ℝ)) • (profileMap m hd₀ hd₁ q.2).down.val +
      ((q.1 : ℝ) * d) • q.2.down.val, by
    have h₁ := mem_closedBall_zero_iff.1 (profileMap m hd₀ hd₁ q.2).down.property
    have h₂ := mem_closedBall_zero_iff.1 q.2.down.property
    have ht₀ := q.1.property.1
    have ht₁ := q.1.property.2
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (mul_nonneg ht₀ hd₀)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1 - (q.1 : ℝ)),
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht₀ hd₀)]⟩, by fun_prop⟩

omit [TopologicalSpace M] in
private theorem coe_profileHomotopy_down (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (q : I × TopCat.disk.{u} m) :
    ((profileHomotopy m hd₀ hd₁ q).down : EuclideanSpace ℝ (Fin m)) =
      (1 - (q.1 : ℝ)) • (profileMap m hd₀ hd₁ q.2).down.val + ((q.1 : ℝ) * d) • q.2.down.val :=
  (rfl)

variable (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
  (d : I)

include hε hdisc in
private theorem negativeDisc_mul_sq_subset (i : ι) :
    closedBall 0 √(ε * (d : ℝ) ^ 2) ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (φ i).target :=
  closedBall_sqrt_inter_subset_of_le (mul_sq_le hε d) (hdisc i)

variable (r : C({x | f x ≤ c - ε * (d : ℝ) ^ 2}, {x | f x ≤ c - ε}))

/-- The inner piece of the disc map of `widthChangeMap`: the point `x` of the ball of radius `1/2`
goes to the point `2x` of the `i`-th cell of the attachment at width `ε`. -/
private def widthChangeInner (i : ι) :
    C(PUnit.{u + 1} × closedBall (0 : EuclideanSpace ℝ (Fin (k i))) 2⁻¹,
      morseCellAttachment φ k hk hε hdisc hf) :=
  ((morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
    (ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹))).comp ContinuousMap.snd

/-- The outer piece of the disc map of `widthChangeMap`: the point with annulus coordinates
`(s, θ)` goes to the retraction `r` of the point of the negative-coordinate annulus of radius
`d + (1 - d)(1 - s)`, in the lower sublevel of the attachment at width `ε`. -/
private def widthChangeOuter (i : ι) :
    C(PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} (k i)),
      morseCellAttachment φ k hk hε hdisc hf) :=
  (morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp (r.comp
    (((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d).comp
      ⟨fun q ↦ (σ q.2.1, q.2.2), by fun_prop⟩))

variable (hr : ∀ x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}, f x ≤ c - ε → (r x : M) = x)

include hr in
/-- The retraction `r` fixes the outer circle of the annulus, which is the boundary sphere of the
cell at width `ε`. -/
private theorem retraction_morseAnnulusMap_one (i : ι) (θ : TopCat.diskBoundary.{u} (k i)) :
    r ((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (1, θ)) =
      (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ := by
  have h := (φ i).coe_morseAnnulusMap_one (hk i) hε (hdisc i) (hf i) d θ
  exact Subtype.ext
    ((hr _ (h ▸ ((φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ).property)).trans h)

omit d r in
/-- The pointwise form of `TauCeti.morseAttachingMap_comp_morseCellAttachmentIncl`. -/
private theorem morseCellAttachmentIncl_morseAttachingMap (i : ι)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    morseCellAttachmentIncl φ k hk hε hdisc hf
        ((φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ) =
      morseCellAttachmentCell φ k hk hε hdisc hf i (TopCat.diskBoundaryInclusion (k i) θ) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    morseAttachingMap_comp_morseCellAttachmentIncl]

include hr in
/-- On the seam `‖x‖ = 1/2` the two pieces of the disc map of `widthChangeMap` agree: both are the
boundary point `θ` of the `i`-th cell, which `r` fixes. -/
private theorem widthChangeOuter_zero (i : ι) (p : PUnit.{u + 1})
    (θ : TopCat.diskBoundary.{u} (k i)) :
    widthChangeOuter φ k hk hε hdisc hf d r i (p, 0, θ) =
      widthChangeInner φ k hk hε hdisc hf i
        (p, ⟨(2 : ℝ)⁻¹ • θ.down.val,
          TopCat.smul_diskBoundary_mem_closedBall (by norm_num) θ⟩) := by
  rw [widthChangeOuter, widthChangeInner]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, symm_zero]
  rw [retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr]
  refine (morseCellAttachmentIncl_morseAttachingMap φ k hk hε hdisc hf i θ).trans
    (congrArg _ (ULift.ext (Subtype.ext ?_)))
  rw [TopCat.coe_diskBoundaryInclusion_apply_down, coe_ballScale_down]
  exact (inv_smul_smul₀ (by norm_num : (2⁻¹ : ℝ) ≠ 0) _).symm

/-- The disc map of `widthChangeMap` on the `i`-th cell: the point `x` goes to the point `2x` of
the `i`-th cell of the attachment at width `ε` when `‖x‖ ≤ 1/2`, and otherwise to the retraction
`r` of the point of the negative-coordinate annulus of radius `d + (1 - d)(2 - 2‖x‖)` in the
direction of `x`. -/
private def widthChangeCellMap (i : ι) :
    C(TopCat.disk.{u} (k i), morseCellAttachment φ k hk hε hdisc hf) :=
  (TopCat.discGlue (by norm_num : (0 : ℝ) < 2⁻¹) (widthChangeInner φ k hk hε hdisc hf i)
    (widthChangeOuter φ k hk hε hdisc hf d r i)
    (widthChangeOuter_zero φ k hk hε hdisc hf d r hr i)).comp
    ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _))

private theorem widthChangeCellMap_of_norm_le (i : ι) {x : TopCat.disk.{u} (k i)}
    (hx : ‖x.down.val‖ ≤ 2⁻¹) :
    widthChangeCellMap φ k hk hε hdisc hf d r hr i x =
      morseCellAttachmentCell φ k hk hε hdisc hf i
        (ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹)
          ⟨x.down.val, mem_closedBall_zero_iff.2 hx⟩) :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hx

private theorem widthChangeCellMap_of_le_norm (i : ι) {x : TopCat.disk.{u} (k i)}
    (hx : 2⁻¹ ≤ ‖x.down.val‖) :
    widthChangeCellMap φ k hk hε hdisc hf d r hr i x =
      morseCellAttachmentIncl φ k hk hε hdisc hf
        (r ((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d
          (σ (TopCat.annulusParam 2⁻¹ x), TopCat.annulusDir (by norm_num) ⟨x, hx⟩))) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hx

omit hr in
/-- The annulus point with radial parameter `0` is the attaching point at width `εd²`. -/
private theorem morseAnnulusMap_zero (i : ι) (θ : TopCat.diskBoundary.{u} (k i)) :
    (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (0, θ) =
      (φ i).morseAttachingMap (hk i) (mul_sq_nonneg hε d)
        (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ := by
  refine Subtype.ext ?_
  rw [(φ i).coe_morseAnnulusMap_zero, OpenPartialHomeomorph.morseCellMap_smul _ d.property.1]
  exact ((φ i).coe_morseAttachingMap_apply _ _ _ _ θ).symm

/-- On the boundary sphere, the disc map of `widthChangeMap` is `r` composed with the attaching
map at width `εd²`. -/
private theorem widthChangeCellMap_diskBoundaryInclusion (i : ι)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    widthChangeCellMap φ k hk hε hdisc hf d r hr i (TopCat.diskBoundaryInclusion (k i) θ) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (r
        ((φ i).morseAttachingMap (hk i) (mul_sq_nonneg hε d)
          (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ)) := by
  have hθ : (2⁻¹ : ℝ) ≤ ‖(TopCat.diskBoundaryInclusion (k i) θ).down.val‖ := by
    rw [TopCat.norm_diskBoundaryInclusion]
    norm_num
  rw [widthChangeCellMap_of_le_norm φ k hk hε hdisc hf d r hr i hθ,
    TopCat.annulusParam_of_norm_eq_one (by norm_num) (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion, symm_one, morseAnnulusMap_zero]

/-- **The width-change map** `M_{c-εd²} ∪_{α'} ⨆ᵢ D^{k i} → M_{c-ε} ∪_α ⨆ᵢ D^{k i}` from the
attachment at width `εd²` to the attachment at width `ε` of the same charts. It is the retraction
`r` on the lower sublevel `M_{c-εd²}`, and `TauCeti.widthChangeCellMap` on the `i`-th cell. -/
private def widthChangeMap :
    morseCellAttachment φ k hk (mul_sq_nonneg hε d) (negativeDisc_mul_sq_subset φ k hε hdisc d)
        hf ⟶
      morseCellAttachment φ k hk hε hdisc hf :=
  morseCellAttachmentDesc φ k hk (mul_sq_nonneg hε d) (negativeDisc_mul_sq_subset φ k hε hdisc d)
    hf (TopCat.ofHom r ≫ morseCellAttachmentIncl φ k hk hε hdisc hf)
    (fun i ↦ TopCat.ofHom (widthChangeCellMap φ k hk hε hdisc hf d r hr i)) fun i ↦ by
      ext θ
      exact (widthChangeCellMap_diskBoundaryInclusion φ k hk hε hdisc hf d r hr i θ).symm

@[simp]
private theorem widthChangeMap_morseCellAttachmentIncl (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}) :
    widthChangeMap φ k hk hε hdisc hf d r hr
        (morseCellAttachmentIncl φ k hk (mul_sq_nonneg hε d)
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (r x) :=
  ConcreteCategory.congr_hom (morseCellAttachmentIncl_desc φ k hk
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (mul_sq_nonneg hε d) _ _ _) x

@[simp]
private theorem widthChangeMap_morseCellAttachmentCell (i : ι) (x : TopCat.disk.{u} (k i)) :
    widthChangeMap φ k hk hε hdisc hf d r hr
        (morseCellAttachmentCell φ k hk (mul_sq_nonneg hε d)
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i x) =
      widthChangeCellMap φ k hk hε hdisc hf d r hr i x :=
  ConcreteCategory.congr_hom (morseCellAttachmentCell_desc φ k hk
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (mul_sq_nonneg hε d) _ _ _ i) x

omit d r hr in
/-- Continuous maps out of an attachment agree when they agree on the lower sublevel and on every
cell. -/
private theorem morseCellAttachment_continuousMap_ext {Y : Type*} [TopologicalSpace Y]
    {F G : C(morseCellAttachment φ k hk hε hdisc hf, Y)}
    (h₀ : ∀ x, F (morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      G (morseCellAttachmentIncl φ k hk hε hdisc hf x))
    (h : ∀ i w, F (morseCellAttachmentCell φ k hk hε hdisc hf i w) =
      G (morseCellAttachmentCell φ k hk hε hdisc hf i w)) :
    F = G := by
  ext y
  have hy : y ∈ (univ : Set (morseCellAttachment φ k hk hε hdisc hf)) := mem_univ y
  rw [← range_morseCellAttachmentIncl_union_iUnion_range_morseCellAttachmentCell φ k hk hdisc hf
    hε] at hy
  obtain ⟨x, rfl⟩ | hy := hy
  · exact h₀ x
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy
    exact h i w

omit d r hr in
/-- A homotopy out of an attachment, given as a continuous map on
`I × (M_{c-ε} ∪_α ⨆ᵢ D^{k i})` which is constant in time at the points of a set `S` of the lower
sublevel: a homotopy from its time `0` slice to its time `1` slice relative to `S`. -/
private def morseCellAttachmentHomotopyRel {Y : Type*} [TopologicalSpace Y]
    (H : C(I × morseCellAttachment φ k hk hε hdisc hf, Y)) (S : Set {x | f x ≤ c - ε})
    (hS : ∀ t, ∀ x ∈ S, H (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      H (0, morseCellAttachmentIncl φ k hk hε hdisc hf x)) :
    (H.curry 0).HomotopyRel (H.curry 1) (morseCellAttachmentIncl φ k hk hε hdisc hf '' S) where
  toFun := H
  continuous_toFun := H.continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl
  prop' := by
    rintro t _ ⟨x, hx, rfl⟩
    exact hS t x hx

omit r hr in
/-- The point of the negative-coordinate annulus with radial parameter `s` is the point of the cell
at width `ε` with coordinates `(d + (1 - d) s) θ`. -/
private theorem coe_morseAnnulusMap_eq (i : ι) (s : I) (θ : TopCat.diskBoundary.{u} (k i)) :
    ((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (s, θ) : M) =
      (φ i).morseCellMap (hk i) ε (((d : ℝ) + (1 - d) * s) • (θ.down : EuclideanSpace ℝ _)) := by
  rw [(φ i).coe_morseAnnulusMap_apply, TopCat.coe_annulusPoint]

variable (R : C({x | f x ≤ c + ε}, {x | f x ≤ c + ε * (d : ℝ) ^ 2}))
  (hR : ∀ x : {x | f x ≤ c + ε}, f x ≤ c + ε * (d : ℝ) ^ 2 → (R x : M) = x)

omit r hr in
/-- A left inverse of the comparison map at width `εd²` sends a point of the lower sublevel
`M_{c-εd²}` to that point of the attachment. -/
private theorem leftInverse_apply_of_le
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) (x : M) (hx : f x ≤ c - ε * (d : ℝ) ^ 2)
    (hx' : f x ≤ c + ε * (d : ℝ) ^ 2) :
    g ⟨x, hx'⟩ = morseCellAttachmentIncl φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf ⟨x, hx⟩ := by
  rw [← hg (morseCellAttachmentIncl φ k hk (mul_sq_nonneg hε d)
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf ⟨x, hx⟩)]
  congr 1
  exact Subtype.ext (coe_morseCellComparison_morseCellAttachmentIncl _ _ _ _ _ _ ⟨x, hx⟩).symm

omit r hr in
/-- A left inverse of the comparison map at width `εd²` sends the point of a cell to that point of
the attachment. -/
private theorem leftInverse_apply_morseCellMap
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) (i : ι) (w : TopCat.disk.{u} (k i))
    (hw : f ((φ i).morseCellMap (hk i) (ε * (d : ℝ) ^ 2) w.down) ≤ c + ε * (d : ℝ) ^ 2) :
    g ⟨(φ i).morseCellMap (hk i) (ε * (d : ℝ) ^ 2) w.down, hw⟩ =
      morseCellAttachmentCell φ k hk (mul_sq_nonneg hε d)
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i w := by
  rw [← hg (morseCellAttachmentCell φ k hk (mul_sq_nonneg hε d)
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i w)]
  congr 1
  exact Subtype.ext (coe_morseCellComparison_morseCellAttachmentCell _ _ _ _ _ _ _ _).symm

/-- The candidate homotopy inverse `g₀ = W ∘ g ∘ R : M_{c+ε} → M_{c-ε} ∪_α ⨆ᵢ D^{k i}` of the
comparison map at width `ε`, from a retraction `R` of `M_{c+ε}` onto `M_{c+εd²}`, a left inverse
`g` of the comparison map at width `εd²`, and the width-change map `W`. -/
private def widthChangeInverse
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) :
    C({x | f x ≤ c + ε}, morseCellAttachment φ k hk hε hdisc hf) :=
  (widthChangeMap φ k hk hε hdisc hf d r hr).hom.comp (g.comp R)

include hR in
/-- `g₀` is the identity on the lower sublevel. -/
private theorem widthChangeInverse_sublevelInclusion
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) (x : {x | f x ≤ c - ε}) :
    widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (sublevelInclusion f (c - ε) (c + ε) (by linarith) x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf x := by
  have hx₁ : f x ≤ c - ε * (d : ℝ) ^ 2 := x.property.trans (sub_le_sub_mul_sq hε d)
  have hx₂ : f x ≤ c + ε * (d : ℝ) ^ 2 := hx₁.trans (by nlinarith [mul_sq_nonneg hε d])
  have hRx : R (sublevelInclusion f (c - ε) (c + ε) (by linarith) x) = ⟨x, hx₂⟩ :=
    Subtype.ext ((hR _ (by rw [coe_sublevelInclusion_apply]; exact hx₂)).trans
      (coe_sublevelInclusion_apply _ _ _))
  rw [widthChangeInverse, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hRx,
    leftInverse_apply_of_le φ k hk hε hdisc hf d g hg x hx₁ hx₂]
  refine (widthChangeMap_morseCellAttachmentIncl φ k hk hε hdisc hf d r hr _).trans ?_
  congr 1
  exact Subtype.ext (hr _ x.property)

include hR in
/-- On the image of a point `w` of the `i`-th cell with `‖w‖ ≤ d`, `g₀` is the width-change disc
map at `d⁻¹ w`. -/
private theorem widthChangeInverse_morseCellAttachmentCell_of_norm_le (hd : 0 < (d : ℝ))
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) (i : ι) {w : TopCat.disk.{u} (k i)}
    (hw : ‖w.down.val‖ ≤ d) :
    widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentCell φ k hk hε hdisc hf i w)) =
      widthChangeCellMap φ k hk hε hdisc hf d r hr i
        (ballScale (k i) hd ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) := by
  set y := ballScale (k i) hd ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩
  have hcoe : (φ i).morseCellMap (hk i) ε w.down =
      (φ i).morseCellMap (hk i) (ε * (d : ℝ) ^ 2) y.down := by
    rw [coe_ballScale_down, ← OpenPartialHomeomorph.morseCellMap_smul _ hd.le,
      smul_inv_smul₀ hd.ne']
  have hle : f ((φ i).morseCellMap (hk i) (ε * (d : ℝ) ^ 2) y.down) ≤ c + ε * (d : ℝ) ^ 2 := by
    rw [← hcoe]
    exact ((φ i).apply_morseCellMap_le (hdisc i) (hf i) (hk i)
      (mem_closedBall_zero_iff.1 w.down.property)).trans (by nlinarith [mul_sq_nonneg hε d])
  have hRw : R (morseCellComparison φ k hk hε hdisc hf
      (morseCellAttachmentCell φ k hk hε hdisc hf i w)) = ⟨_, hle⟩ := by
    refine Subtype.ext ((hR _ ?_).trans ?_)
    · rw [coe_morseCellComparison_morseCellAttachmentCell, hcoe]
      exact hle
    · rw [coe_morseCellComparison_morseCellAttachmentCell, hcoe]
  rw [widthChangeInverse, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hRw,
    leftInverse_apply_morseCellMap φ k hk hε hdisc hf d g hg i y hle]
  exact widthChangeMap_morseCellAttachmentCell φ k hk hε hdisc hf d r hr i y

include hR in
/-- On the image of a point `w` of the `i`-th cell with `d ≤ ‖w‖`, `g₀` is the retraction `r` of
that point, which lies in the lower sublevel `M_{c-εd²}`. -/
private theorem widthChangeInverse_morseCellAttachmentCell_of_le_norm
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) (i : ι) {w : TopCat.disk.{u} (k i)}
    (hw : (d : ℝ) ≤ ‖w.down.val‖) :
    widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentCell φ k hk hε hdisc hf i w)) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (r ⟨(φ i).morseCellMap (hk i) ε w.down, by
        simp only [mem_ofPred_eq]
        rw [(φ i).apply_morseCellMap_eq_sub_mul_norm_sq (hdisc i) (hf i) (hk i) hε
          (mem_closedBall_zero_iff.1 w.down.property)]
        nlinarith [pow_le_pow_left₀ d.property.1 hw 2]⟩) := by
  have hlo : f ((φ i).morseCellMap (hk i) ε w.down) ≤ c - ε * (d : ℝ) ^ 2 := by
    rw [(φ i).apply_morseCellMap_eq_sub_mul_norm_sq (hdisc i) (hf i) (hk i) hε
      (mem_closedBall_zero_iff.1 w.down.property)]
    nlinarith [pow_le_pow_left₀ d.property.1 hw 2]
  have hle : f ((φ i).morseCellMap (hk i) ε w.down) ≤ c + ε * (d : ℝ) ^ 2 :=
    hlo.trans (by nlinarith [mul_sq_nonneg hε d])
  have hRw : R (morseCellComparison φ k hk hε hdisc hf
      (morseCellAttachmentCell φ k hk hε hdisc hf i w)) = ⟨_, hle⟩ := by
    refine Subtype.ext ((hR _ ?_).trans ?_)
    · rw [coe_morseCellComparison_morseCellAttachmentCell]
      exact hle
    · rw [coe_morseCellComparison_morseCellAttachmentCell]
  rw [widthChangeInverse, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hRw,
    leftInverse_apply_of_le φ k hk hε hdisc hf d g hg _ hlo hle]
  exact widthChangeMap_morseCellAttachmentIncl φ k hk hε hdisc hf d r hr _

omit [TopologicalSpace M] in
/-- The radial parameter of the first stage of the homotopy `g₀ ∘ Φ ≃ id`. At time `t` and annulus
parameter `s`, for the point of norm `ρ = d/2 + (1 - d/2) s` of the annulus `d/2 ≤ ‖w‖ ≤ 1`, it
interpolates linearly between `1` and the parameter, on the negative-coordinate annulus of the
cell, of the point `g₀ (Φ w)`: `2 - 2ρ/d` for `ρ ≤ d` and `(ρ - d)/(1 - d)` for `d ≤ ρ`. -/
private def stageParam (d : ℝ) : C(I × I, I) :=
  ⟨fun q ↦ projIcc 0 1 zero_le_one ((1 - q.1) * max (2 - 2 * (d / 2 + (1 - d / 2) * q.2) / d)
      ((d / 2 + (1 - d / 2) * q.2 - d) / (1 - d)) + q.1),
    continuous_projIcc.comp (by fun_prop)⟩

omit [TopologicalSpace M] in
private theorem coe_stageParam (d : ℝ) (q : I × I) :
    (stageParam d q : ℝ) = projIcc 0 1 zero_le_one ((1 - q.1) * max
      (2 - 2 * (d / 2 + (1 - d / 2) * q.2) / d) ((d / 2 + (1 - d / 2) * q.2 - d) / (1 - d)) +
        q.1) :=
  (rfl)

omit [TopologicalSpace M] in
private theorem stageParam_zero_right {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (t : I) :
    stageParam d (t, 0) = 1 := by
  have h : max (2 - 2 * (d / 2 + (1 - d / 2) * ((0 : I) : ℝ)) / d)
      ((d / 2 + (1 - d / 2) * ((0 : I) : ℝ) - d) / (1 - d)) = 1 := by
    rw [Icc.coe_zero, mul_zero, add_zero, sub_div' (by positivity), max_eq_left]
    · field_simp
      ring
    · rw [div_le_iff₀ (by linarith)]
      field_simp
      nlinarith
  refine Subtype.ext ?_
  rw [coe_stageParam, h]
  simp

omit [TopologicalSpace M] in
private theorem stageParam_one_right {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (t : I) :
    stageParam d (t, 1) = 1 := by
  have h : max (2 - 2 * (d / 2 + (1 - d / 2) * ((1 : I) : ℝ)) / d)
      ((d / 2 + (1 - d / 2) * ((1 : I) : ℝ) - d) / (1 - d)) = 1 := by
    rw [Icc.coe_one, mul_one, max_eq_right]
    · rw [show d / 2 + (1 - d / 2) - d = 1 - d by ring, div_self (by linarith)]
    · rw [show d / 2 + (1 - d / 2) - d = 1 - d by ring, div_self (by linarith)]
      rw [show d / 2 + (1 - d / 2) = (1 : ℝ) by ring, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ hd₀]
      nlinarith
  refine Subtype.ext ?_
  rw [coe_stageParam, h]
  simp

omit [TopologicalSpace M] in
private theorem stageParam_one_left (d : ℝ) (s : I) : stageParam d (1, s) = 1 := by
  refine Subtype.ext ?_
  rw [coe_stageParam]
  simp

variable (hd₀ : 0 < (d : ℝ)) (hd₁ : (d : ℝ) < 1)

include hr hd₀ hd₁ in
/-- On the seam `‖w‖ = d/2`, the two pieces of the first stage agree. -/
private theorem stageOneOuter_zero (i : ι) (t : I) (θ : TopCat.diskBoundary.{u} (k i)) :
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp (r.comp
      (((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d).comp
        ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦ (stageParam d (q.1, q.2.1), q.2.2),
          by fun_prop⟩))) (t, 0, θ) =
      (((morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
        (ballScale (k i) (half_pos hd₀))).comp ContinuousMap.snd)
        (t, ⟨((d : ℝ) / 2) • θ.down.val,
          TopCat.smul_diskBoundary_mem_closedBall (half_pos hd₀).le θ⟩) := by
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [stageParam_zero_right hd₀ hd₁, retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr]
  refine (morseCellAttachmentIncl_morseAttachingMap φ k hk hε hdisc hf i θ).trans
    (congrArg _ (ULift.ext (Subtype.ext ?_)))
  rw [TopCat.coe_diskBoundaryInclusion_apply_down, coe_ballScale_down]
  exact (inv_smul_smul₀ (half_pos hd₀).ne' _).symm

/-- The first stage of the homotopy `g₀ ∘ Φ ≃ id` on the `i`-th cell. The ball `‖w‖ ≤ d/2` is
scaled onto the cell, and the annulus `d/2 ≤ ‖w‖ ≤ 1` goes to the retraction `r` of the
negative-coordinate annulus of the cell, at the radial parameter `TauCeti.stageParam`. -/
private def stageOneMap (i : ι) :
    C(I × TopCat.disk.{u} (k i), morseCellAttachment φ k hk hε hdisc hf) :=
  TopCat.discGlue (half_pos hd₀) (((morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
      (ballScale (k i) (half_pos hd₀))).comp ContinuousMap.snd)
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp (r.comp
      (((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d).comp
        ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦ (stageParam d (q.1, q.2.1), q.2.2),
          by fun_prop⟩)))
    (stageOneOuter_zero φ k hk hε hdisc hf d r hr hd₀ hd₁ i)

private theorem stageOneMap_of_norm_le (i : ι) (t : I) {w : TopCat.disk.{u} (k i)}
    (hw : ‖w.down.val‖ ≤ (d : ℝ) / 2) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ hd₁ i (t, w) =
      morseCellAttachmentCell φ k hk hε hdisc hf i
        (ballScale (k i) (half_pos hd₀) ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hw

private theorem stageOneMap_of_le_norm (i : ι) (t : I) {w : TopCat.disk.{u} (k i)}
    (hw : (d : ℝ) / 2 ≤ ‖w.down.val‖) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ hd₁ i (t, w) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (r ((φ i).morseAnnulusMap (hk i) hε (hdisc i)
        (hf i) d (stageParam d (t, TopCat.annulusParam ((d : ℝ) / 2) w),
          TopCat.annulusDir (half_pos hd₀) ⟨w, hw⟩))) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hw

/-- On the boundary sphere the first stage is the attaching map at every time. -/
private theorem stageOneMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ hd₁ i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
        (t, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ) := by
  have hθ : (d : ℝ) / 2 ≤ ‖(TopCat.diskBoundaryInclusion (k i) θ).down.val‖ := by
    rw [TopCat.norm_diskBoundaryInclusion]
    linarith
  rw [stageOneMap_of_le_norm φ k hk hε hdisc hf d r hr hd₀ hd₁ i t hθ,
    TopCat.annulusParam_of_norm_eq_one (by linarith) (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion, stageParam_one_right hd₀ hd₁,
    retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr]
  rfl

/-- The second stage of the homotopy `g₀ ∘ Φ ≃ id` on the `i`-th cell: the clamp map followed by the
characteristic map of the cell. -/
private def stageTwoMap (i : ι) :
    C(I × TopCat.disk.{u} (k i), morseCellAttachment φ k hk hε hdisc hf) :=
  (morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
    (clampMap (k i) (half_pos hd₀) (by linarith))

private theorem stageTwoMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageTwoMap φ k hk hε hdisc hf d hd₀ hd₁ i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
        (t, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ) := by
  rw [stageTwoMap, ContinuousMap.comp_apply, clampMap_diskBoundaryInclusion]
  exact (morseCellAttachmentIncl_morseAttachingMap φ k hk hε hdisc hf i θ).symm

include hd₀ hd₁ in
/-- At time `0`, the radial parameter of the first stage at the point `w` of norm `ρ ≤ d` is
`2 - 2ρ/d`. -/
private theorem coe_stageParam_zero_of_le {m : ℕ} {w : TopCat.disk.{u} m}
    (hw : (d : ℝ) / 2 ≤ ‖w.down.val‖) (hw' : ‖w.down.val‖ ≤ d) :
    (stageParam d (0, TopCat.annulusParam ((d : ℝ) / 2) w) : ℝ) =
      2 - 2 * ‖w.down.val‖ / d := by
  have hρ := TopCat.add_one_sub_mul_annulusParam (show (d : ℝ) / 2 ≤ 1 by linarith) hw
  rw [coe_stageParam, Icc.coe_zero, sub_zero, one_mul, add_zero, hρ, max_eq_left,
    projIcc_of_mem]
  · constructor
    · rw [sub_nonneg, div_le_iff₀ hd₀]
      linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hd₀]
      linarith
  · calc (‖w.down.val‖ - d) / (1 - d) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      _ ≤ 2 - 2 * ‖w.down.val‖ / d := by
          rw [sub_nonneg, div_le_iff₀ hd₀]
          linarith

include hd₀ hd₁ in
/-- At time `0`, the radial parameter of the first stage at the point `w` of norm `d ≤ ρ` is
`(ρ - d)/(1 - d)`. -/
private theorem coe_stageParam_zero_of_ge {m : ℕ} {w : TopCat.disk.{u} m}
    (hw : (d : ℝ) ≤ ‖w.down.val‖) :
    (stageParam d (0, TopCat.annulusParam ((d : ℝ) / 2) w) : ℝ) =
      (‖w.down.val‖ - d) / (1 - d) := by
  have hρ := TopCat.add_one_sub_mul_annulusParam (show (d : ℝ) / 2 ≤ 1 by linarith)
    (le_trans (by linarith) hw)
  have hw₁ : ‖w.down.val‖ ≤ 1 := mem_closedBall_zero_iff.1 w.down.property
  rw [coe_stageParam, Icc.coe_zero, sub_zero, one_mul, add_zero, hρ, max_eq_right,
    projIcc_of_mem]
  · constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]
      linarith
  · calc 2 - 2 * ‖w.down.val‖ / d ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hd₀]
          linarith
      _ ≤ (‖w.down.val‖ - d) / (1 - d) := div_nonneg (by linarith) (by linarith)

include hR in
/-- At time `0` the first stage is `g₀ ∘ Φ` on the `i`-th cell. -/
private theorem stageOneMap_zero
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) (i : ι) (w : TopCat.disk.{u} (k i)) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ hd₁ i (0, w) =
      widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (morseCellComparison φ k hk hε hdisc hf
          (morseCellAttachmentCell φ k hk hε hdisc hf i w)) := by
  rcases le_total ‖w.down.val‖ ((d : ℝ) / 2) with hw | hw
  · -- On the inner ball both maps scale `w` onto the cell, by `(d/2)⁻¹` and by `2 d⁻¹`.
    have hwd : ‖w.down.val‖ ≤ d := hw.trans (by linarith)
    have hy : ‖(ballScale (k i) hd₀ ⟨w.down.val, mem_closedBall_zero_iff.2 hwd⟩).down.val‖ ≤
        2⁻¹ := by
      rw [coe_ballScale_down, norm_smul, norm_inv, Real.norm_of_nonneg hd₀.le,
        inv_mul_le_iff₀ hd₀]
      linarith
    rw [stageOneMap_of_norm_le (hw := hw),
      widthChangeInverse_morseCellAttachmentCell_of_norm_le (hR := hR) (hd := hd₀) (hg := hg)
        (hw := hwd), widthChangeCellMap_of_norm_le (hx := hy)]
    refine congrArg _ (ULift.ext (Subtype.ext ?_))
    rw [coe_ballScale_down, coe_ballScale_down, coe_ballScale_down, smul_smul]
    congr 1
    ring
  have hwpos : 0 < ‖w.down.val‖ := lt_of_lt_of_le (half_pos hd₀) hw
  rw [stageOneMap_of_le_norm (hw := hw)]
  rcases le_total ‖w.down.val‖ d with hwd | hwd
  · -- On the annulus `d/2 ≤ ‖w‖ ≤ d` both maps go to the retraction of the annulus point of radius
    -- `d + (1 - d)(2 - 2‖w‖/d)` in the direction of `w`.
    set y := ballScale (k i) hd₀ ⟨w.down.val, mem_closedBall_zero_iff.2 hwd⟩
    have hyn : ‖y.down.val‖ = ‖w.down.val‖ / d := by
      rw [coe_ballScale_down, norm_smul, norm_inv, Real.norm_of_nonneg hd₀.le, inv_mul_eq_div]
    have hy : 2⁻¹ ≤ ‖y.down.val‖ := by
      rw [hyn, le_div_iff₀ hd₀]
      linarith
    rw [widthChangeInverse_morseCellAttachmentCell_of_norm_le (hR := hR) (hd := hd₀) (hg := hg)
        (hw := hwd), widthChangeCellMap_of_le_norm (hx := hy)]
    congr 2
    refine Subtype.ext ?_
    have hs := TopCat.add_one_sub_mul_annulusParam (show (2⁻¹ : ℝ) ≤ 1 by norm_num) hy
    rw [coe_morseAnnulusMap_eq, coe_morseAnnulusMap_eq, TopCat.coe_annulusDir,
      TopCat.coe_annulusDir, coe_stageParam_zero_of_le d hd₀ hd₁ hw hwd, coe_symm_eq, hyn,
      coe_ballScale_down, smul_smul, smul_smul, smul_smul]
    congr 2
    rw [hyn] at hs
    field_simp
    field_simp at hs
    nlinarith
  · -- On the annulus `d ≤ ‖w‖` the first stage reaches the radius `‖w‖`, so both maps go to the
    -- retraction of the point `w` of the cell.
    rw [widthChangeInverse_morseCellAttachmentCell_of_le_norm (hR := hR) (hg := hg) (hw := hwd)]
    congr 2
    refine Subtype.ext ?_
    rw [coe_morseAnnulusMap_eq, TopCat.coe_annulusDir, coe_stageParam_zero_of_ge d hd₀ hd₁ hwd,
      smul_smul]
    convert congrArg ((φ i).morseCellMap (hk i) ε) (one_smul ℝ w.down.val)
    field_simp
    ring

/-- The first stage ends where the second begins. -/
private theorem stageOneMap_one (i : ι) (w : TopCat.disk.{u} (k i)) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ hd₁ i (1, w) =
      stageTwoMap φ k hk hε hdisc hf d hd₀ hd₁ i (0, w) := by
  rcases le_total ‖w.down.val‖ ((d : ℝ) / 2) with hw | hw
  · rw [stageOneMap_of_norm_le (hw := hw), stageTwoMap, ContinuousMap.comp_apply]
    refine congrArg _ (ULift.ext (Subtype.ext ?_))
    rw [coe_ballScale_down, coe_clampMap_down, Icc.coe_zero, mul_zero, add_zero, max_eq_left hw]
  · rw [stageOneMap_of_le_norm (hw := hw), stageParam_one_left,
      retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr,
      morseCellAttachmentIncl_morseAttachingMap, stageTwoMap, ContinuousMap.comp_apply]
    refine congrArg _ (ULift.ext (Subtype.ext ?_))
    rw [TopCat.coe_diskBoundaryInclusion_apply_down, TopCat.coe_annulusDir, coe_clampMap_down,
      Icc.coe_zero, mul_zero, add_zero, max_eq_right hw]

/-- The first stage of the homotopy `g₀ ∘ Φ ≃ id`, glued from `TauCeti.stageOneMap` on the cells
and the identity on the lower sublevel. -/
private def stageOneHomotopy :
    C(I × morseCellAttachment φ k hk hε hdisc hf, morseCellAttachment φ k hk hε hdisc hf) :=
  morseCellAttachmentProdDesc φ k hk hdisc hf hε
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
    (stageOneMap φ k hk hε hdisc hf d r hr hd₀ hd₁)
    (stageOneMap_diskBoundaryInclusion φ k hk hε hdisc hf d r hr hd₀ hd₁)

/-- The second stage of the homotopy `g₀ ∘ Φ ≃ id`, glued from `TauCeti.stageTwoMap` on the cells
and the identity on the lower sublevel. -/
private def stageTwoHomotopy :
    C(I × morseCellAttachment φ k hk hε hdisc hf, morseCellAttachment φ k hk hε hdisc hf) :=
  morseCellAttachmentProdDesc φ k hk hdisc hf hε
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
    (stageTwoMap φ k hk hε hdisc hf d hd₀ hd₁)
    (stageTwoMap_diskBoundaryInclusion φ k hk hε hdisc hf d hd₀ hd₁)

private theorem stageOneHomotopy_morseCellAttachmentIncl (t : I) (x : {x | f x ≤ c - ε}) :
    stageOneHomotopy φ k hk hε hdisc hf d r hr hd₀ hd₁
        (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf x := by
  rw [stageOneHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

omit r hr in
private theorem stageTwoHomotopy_morseCellAttachmentIncl (t : I) (x : {x | f x ≤ c - ε}) :
    stageTwoHomotopy φ k hk hε hdisc hf d hd₀ hd₁
        (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf x := by
  rw [stageTwoHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

include hR in
/-- The first stage starts at `g₀ ∘ Φ`. -/
private theorem stageOneHomotopy_zero
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) :
    (stageOneHomotopy φ k hk hε hdisc hf d r hr hd₀ hd₁).curry 0 =
      (widthChangeInverse φ k hk hε hdisc hf d r hr R g).comp
        (morseCellComparison φ k hk hε hdisc hf).hom := by
  refine morseCellAttachment_continuousMap_ext φ k hk hε hdisc hf (fun x ↦ ?_) fun i w ↦ ?_
  · have hΦ : morseCellComparison φ k hk hε hdisc hf
        (morseCellAttachmentIncl φ k hk hε hdisc hf x) =
        sublevelInclusion f (c - ε) (c + ε) (by linarith) x :=
      Subtype.ext ((coe_morseCellComparison_morseCellAttachmentIncl _ _ _ _ _ _ x).trans
        (coe_sublevelInclusion_apply _ _ _).symm)
    refine Eq.trans ?_ (congrArg (widthChangeInverse φ k hk hε hdisc hf d r hr R g) hΦ).symm
    rw [widthChangeInverse_sublevelInclusion (hR := hR) (hg := hg), ContinuousMap.curry_apply,
      stageOneHomotopy_morseCellAttachmentIncl]
  · rw [ContinuousMap.curry_apply, stageOneHomotopy,
      morseCellAttachmentProdDesc_morseCellAttachmentCell, ContinuousMap.comp_apply,
      stageOneMap_zero (hR := hR) (hg := hg)]

/-- The first stage ends where the second begins. -/
private theorem stageOneHomotopy_one :
    (stageOneHomotopy φ k hk hε hdisc hf d r hr hd₀ hd₁).curry 1 =
      (stageTwoHomotopy φ k hk hε hdisc hf d hd₀ hd₁).curry 0 := by
  refine morseCellAttachment_continuousMap_ext φ k hk hε hdisc hf (fun x ↦ ?_) fun i w ↦ ?_
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      stageOneHomotopy_morseCellAttachmentIncl, stageTwoHomotopy_morseCellAttachmentIncl]
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply, stageOneHomotopy, stageTwoHomotopy,
      morseCellAttachmentProdDesc_morseCellAttachmentCell,
      morseCellAttachmentProdDesc_morseCellAttachmentCell]
    exact stageOneMap_one φ k hk hε hdisc hf d r hr hd₀ hd₁ i w

omit r hr in
/-- The second stage ends at the identity. -/
private theorem stageTwoHomotopy_one :
    (stageTwoHomotopy φ k hk hε hdisc hf d hd₀ hd₁).curry 1 = ContinuousMap.id _ := by
  refine morseCellAttachment_continuousMap_ext φ k hk hε hdisc hf (fun x ↦ ?_) fun i w ↦ ?_
  · rw [ContinuousMap.curry_apply, stageTwoHomotopy_morseCellAttachmentIncl]
    rfl
  · rw [ContinuousMap.curry_apply, stageTwoHomotopy,
      morseCellAttachmentProdDesc_morseCellAttachmentCell, stageTwoMap, ContinuousMap.comp_apply,
      clampMap_one]
    rfl

include hR hd₀ hd₁ in
/-- **`g₀` is a left homotopy inverse of the comparison map at width `ε`.** The composite
`g₀ ∘ Φ` of the comparison map `Φ : M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}` with
`g₀ = W ∘ g ∘ R` is homotopic to the identity relative to the lower sublevel, first by the first
stage, which shrinks the annulus `d/2 ≤ ‖w‖ ≤ 1` of each cell onto the boundary sphere inside
the lower sublevel, then by the second stage, which unscales the inner ball. -/
private theorem homotopicRel_widthChangeInverse_comp_morseCellComparison
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)) :
    ((widthChangeInverse φ k hk hε hdisc hf d r hr R g).comp
        (morseCellComparison φ k hk hε hdisc hf).hom).HomotopicRel (ContinuousMap.id _)
      (range (morseCellAttachmentIncl φ k hk hε hdisc hf)) := by
  rw [← image_univ]
  exact ⟨((morseCellAttachmentHomotopyRel φ k hk hε hdisc hf _ univ fun t x _ ↦ by
      rw [stageOneHomotopy_morseCellAttachmentIncl, stageOneHomotopy_morseCellAttachmentIncl]).cast
    (stageOneHomotopy_zero φ k hk hε hdisc hf d r hr R hR hd₀ hd₁ g hg)
    (stageOneHomotopy_one φ k hk hε hdisc hf d r hr hd₀ hd₁)).trans
    ((morseCellAttachmentHomotopyRel φ k hk hε hdisc hf _ univ fun t x _ ↦ by
      rw [stageTwoHomotopy_morseCellAttachmentIncl, stageTwoHomotopy_morseCellAttachmentIncl]).cast
    rfl (stageTwoHomotopy_one φ k hk hε hdisc hf d hd₀ hd₁))⟩

variable (F : C(I × {x | f x ≤ c - ε * (d : ℝ) ^ 2}, {x | f x ≤ c - ε * (d : ℝ) ^ 2}))
  (hF₀ : ∀ x, (F (0, x) : M) = r x) (hF₁ : ∀ x, F (1, x) = x)
  (hFS : ∀ t (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}), f x ≤ c - ε → (F (t, x) : M) = x)

include hFS in
/-- On the seam `‖x‖ = 1/2`, the two pieces of the first stage of `Φ ∘ W ≃ Φ'` agree. -/
private theorem stageAOuter_zero (i : ι) (t : I) (θ : TopCat.diskBoundary.{u} (k i)) :
    ((sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d)).comp (F.comp
      ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦
        (q.1, (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (σ q.2.1, q.2.2)),
        by fun_prop⟩)) (t, 0, θ) =
      ((((φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)).hom.comp
        (ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹))).comp ContinuousMap.snd)
        (t, ⟨(2⁻¹ : ℝ) • θ.down.val, TopCat.smul_diskBoundary_mem_closedBall (by norm_num) θ⟩) := by
  have h := (φ i).coe_morseAnnulusMap_one (hk i) hε (hdisc i) (hf i) d θ
  refine Subtype.ext ?_
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, symm_zero,
    coe_sublevelInclusion_apply]
  rw [hFS _ _ (h ▸ ((φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ).property), h,
    OpenPartialHomeomorph.coe_morseAttachingMap_apply,
    OpenPartialHomeomorph.coe_morseCharacteristicMap_apply, coe_ballScale_down]
  exact congrArg _ (inv_smul_smul₀ (by norm_num : (2⁻¹ : ℝ) ≠ 0) _).symm

/-- The first stage of the homotopy `Φ ∘ W ≃ Φ'` on the `i`-th cell of the attachment at width
`εd²`: the characteristic map at width `ε` of `2x` on the ball `‖x‖ ≤ 1/2`, and the homotopy `F`
from `r` to the identity applied to the negative-coordinate annulus on its complement. -/
private def stageAMap (i : ι) : C(I × TopCat.disk.{u} (k i), {x | f x ≤ c + ε}) :=
  TopCat.discGlue (by norm_num : (0 : ℝ) < 2⁻¹)
    ((((φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)).hom.comp
      (ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹))).comp ContinuousMap.snd)
    ((sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d)).comp (F.comp
      ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦
        (q.1, (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (σ q.2.1, q.2.2)),
        by fun_prop⟩))
    (stageAOuter_zero φ k hk hε hdisc hf d F hFS i)

private theorem stageAMap_of_norm_le (i : ι) (t : I) {x : TopCat.disk.{u} (k i)}
    (hx : ‖x.down.val‖ ≤ 2⁻¹) :
    stageAMap φ k hk hε hdisc hf d F hFS i (t, x) =
      (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)
        (ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹)
          ⟨x.down.val, mem_closedBall_zero_iff.2 hx⟩) :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hx

private theorem stageAMap_of_le_norm (i : ι) (t : I) {x : TopCat.disk.{u} (k i)}
    (hx : 2⁻¹ ≤ ‖x.down.val‖) :
    stageAMap φ k hk hε hdisc hf d F hFS i (t, x) =
      sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d)
        (F (t, (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d
          (σ (TopCat.annulusParam 2⁻¹ x), TopCat.annulusDir (by norm_num) ⟨x, hx⟩))) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hx

private theorem stageAMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageAMap φ k hk hε hdisc hf d F hFS i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d)).comp F)
        (t, (φ i).morseAttachingMap (hk i) (mul_sq_nonneg hε d)
          (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ) := by
  have hθ : (2⁻¹ : ℝ) ≤ ‖(TopCat.diskBoundaryInclusion (k i) θ).down.val‖ := by
    rw [TopCat.norm_diskBoundaryInclusion]
    norm_num
  rw [stageAMap_of_le_norm (hx := hθ),
    TopCat.annulusParam_of_norm_eq_one (by norm_num) (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion, symm_one, morseAnnulusMap_zero]
  rfl

/-- The second stage of the homotopy `Φ ∘ W ≃ Φ'` on the `i`-th cell: the characteristic map at
width `ε` of the straight-line homotopy from `TauCeti.profileMap` to `x ↦ d x`. -/
private def stageBMap (i : ι) : C(I × TopCat.disk.{u} (k i), {x | f x ≤ c + ε}) :=
  ((φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)).hom.comp
    (profileHomotopy (k i) d.property.1 d.property.2)

omit r in
private theorem stageBMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageBMap φ k hk hε hdisc hf d i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d)).comp
        ContinuousMap.snd)
        (t, (φ i).morseAttachingMap (hk i) (mul_sq_nonneg hε d)
          (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ) := by
  have hθ : (2⁻¹ : ℝ) ≤ ‖(TopCat.diskBoundaryInclusion (k i) θ).down.val‖ := by
    rw [TopCat.norm_diskBoundaryInclusion]
    norm_num
  refine Subtype.ext ?_
  rw [stageBMap, ContinuousMap.comp_apply, OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
    coe_profileHomotopy_down, profileMap_of_le_norm (hx := hθ),
    TopCat.annulusParam_of_norm_eq_one (by norm_num) (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion, symm_one, TopCat.coe_annulusPoint, Icc.coe_zero,
    mul_zero, add_zero, TopCat.coe_diskBoundaryInclusion_apply_down, smul_smul, ← add_smul,
    show (1 - (t : ℝ)) * d + t * d = d by ring,
    OpenPartialHomeomorph.morseCellMap_smul _ d.property.1]
  exact ((φ i).coe_morseAttachingMap_apply _ _ _ _ θ).symm.trans
    (coe_sublevelInclusion_apply _ _ _).symm

include hF₀ in
/-- At time `0` the first stage is `Φ ∘ W` on the `i`-th cell. -/
private theorem stageAMap_zero (i : ι) (x : TopCat.disk.{u} (k i)) :
    stageAMap φ k hk hε hdisc hf d F hFS i (0, x) =
      morseCellComparison φ k hk hε hdisc hf
        (widthChangeCellMap φ k hk hε hdisc hf d r hr i x) := by
  rcases le_total ‖x.down.val‖ 2⁻¹ with hx | hx
  · rw [stageAMap_of_norm_le (hx := hx), widthChangeCellMap_of_norm_le (hx := hx)]
    refine Subtype.ext ?_
    rw [OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
      coe_morseCellComparison_morseCellAttachmentCell]
  · rw [stageAMap_of_le_norm (hx := hx), widthChangeCellMap_of_le_norm (hx := hx)]
    refine Subtype.ext ?_
    rw [coe_sublevelInclusion_apply, hF₀, coe_morseCellComparison_morseCellAttachmentIncl]

include hF₁ in
/-- The first stage ends where the second begins. -/
private theorem stageAMap_one (i : ι) (x : TopCat.disk.{u} (k i)) :
    stageAMap φ k hk hε hdisc hf d F hFS i (1, x) = stageBMap φ k hk hε hdisc hf d i (0, x) := by
  refine Subtype.ext ?_
  rw [stageBMap, ContinuousMap.comp_apply, OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
    coe_profileHomotopy_down, Icc.coe_zero, sub_zero, one_smul, zero_mul, zero_smul, add_zero]
  rcases le_total ‖x.down.val‖ 2⁻¹ with hx | hx
  · rw [stageAMap_of_norm_le (hx := hx), profileMap_of_norm_le (hx := hx),
      OpenPartialHomeomorph.coe_morseCharacteristicMap_apply]
  · rw [stageAMap_of_le_norm (hx := hx), profileMap_of_le_norm (hx := hx),
      coe_sublevelInclusion_apply, hF₁, (φ i).coe_morseAnnulusMap_apply]

omit r in
/-- At time `1` the second stage is the comparison map at width `εd²`. -/
private theorem stageBMap_one (i : ι) (x : TopCat.disk.{u} (k i)) :
    stageBMap φ k hk hε hdisc hf d i (1, x) =
      sublevelInclusion f (c + ε * (d : ℝ) ^ 2) (c + ε) (add_mul_sq_le_add hε d)
        (morseCellComparison φ k hk (mul_sq_nonneg hε d) (negativeDisc_mul_sq_subset φ k hε hdisc d)
          hf (morseCellAttachmentCell φ k hk (mul_sq_nonneg hε d)
            (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i x)) := by
  refine Subtype.ext ?_
  rw [stageBMap, ContinuousMap.comp_apply, OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
    coe_profileHomotopy_down, Icc.coe_one, sub_self, zero_smul, zero_add, one_mul,
    OpenPartialHomeomorph.morseCellMap_smul _ d.property.1, coe_sublevelInclusion_apply,
    coe_morseCellComparison_morseCellAttachmentCell]

/-- The first stage of the homotopy `Φ ∘ W ≃ Φ'`, glued from `TauCeti.stageAMap` on the cells and
the homotopy `F` on the lower sublevel `M_{c-εd²}`. -/
private def stageAHomotopy :
    C(I × morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf, {x | f x ≤ c + ε}) :=
  morseCellAttachmentProdDesc φ k hk (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
    (mul_sq_nonneg hε d)
    ((sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d)).comp F)
    (stageAMap φ k hk hε hdisc hf d F hFS)
    (stageAMap_diskBoundaryInclusion φ k hk hε hdisc hf d F hFS)

/-- The second stage of the homotopy `Φ ∘ W ≃ Φ'`, glued from `TauCeti.stageBMap` on the cells and
the inclusion on the lower sublevel `M_{c-εd²}`. -/
private def stageBHomotopy :
    C(I × morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf, {x | f x ≤ c + ε}) :=
  morseCellAttachmentProdDesc φ k hk (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
    (mul_sq_nonneg hε d)
    ((sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d)).comp
      ContinuousMap.snd)
    (stageBMap φ k hk hε hdisc hf d) (stageBMap_diskBoundaryInclusion φ k hk hε hdisc hf d)

private theorem stageAHomotopy_morseCellAttachmentIncl (t : I)
    (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}) :
    stageAHomotopy φ k hk hε hdisc hf d F hFS (t, morseCellAttachmentIncl φ k hk
        (mul_sq_nonneg hε d) (negativeDisc_mul_sq_subset φ k hε hdisc d) hf x) =
      sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d) (F (t, x)) := by
  rw [stageAHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

omit r in
private theorem stageBHomotopy_morseCellAttachmentIncl (t : I)
    (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}) :
    stageBHomotopy φ k hk hε hdisc hf d (t, morseCellAttachmentIncl φ k hk
        (mul_sq_nonneg hε d) (negativeDisc_mul_sq_subset φ k hε hdisc d) hf x) =
      sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε) (sub_mul_sq_le_add hε d) x := by
  rw [stageBHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

include hF₀ in
/-- The first stage starts at `Φ ∘ W`. -/
private theorem stageAHomotopy_zero :
    (stageAHomotopy φ k hk hε hdisc hf d F hFS).curry 0 =
      (morseCellComparison φ k hk hε hdisc hf).hom.comp
        (widthChangeMap φ k hk hε hdisc hf d r hr).hom := by
  refine morseCellAttachment_continuousMap_ext φ k hk (mul_sq_nonneg hε d)
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ContinuousMap.curry_apply, stageAHomotopy_morseCellAttachmentIncl,
      ContinuousMap.comp_apply, widthChangeMap_morseCellAttachmentIncl]
    refine Subtype.ext ?_
    rw [coe_sublevelInclusion_apply, hF₀, coe_morseCellComparison_morseCellAttachmentIncl]
  · rw [ContinuousMap.curry_apply, stageAHomotopy,
      morseCellAttachmentProdDesc_morseCellAttachmentCell, ContinuousMap.comp_apply,
      widthChangeMap_morseCellAttachmentCell, stageAMap_zero (hF₀ := hF₀)]

include hF₁ in
/-- The first stage ends where the second begins. -/
private theorem stageAHomotopy_one :
    (stageAHomotopy φ k hk hε hdisc hf d F hFS).curry 1 =
      (stageBHomotopy φ k hk hε hdisc hf d).curry 0 := by
  refine morseCellAttachment_continuousMap_ext φ k hk (mul_sq_nonneg hε d)
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      stageAHomotopy_morseCellAttachmentIncl, stageBHomotopy_morseCellAttachmentIncl, hF₁]
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply, stageAHomotopy, stageBHomotopy,
      morseCellAttachmentProdDesc_morseCellAttachmentCell,
      morseCellAttachmentProdDesc_morseCellAttachmentCell, stageAMap_one (hF₁ := hF₁)]

omit r in
/-- The second stage ends at the comparison map at width `εd²`. -/
private theorem stageBHomotopy_one :
    (stageBHomotopy φ k hk hε hdisc hf d).curry 1 =
      (sublevelInclusion f (c + ε * (d : ℝ) ^ 2) (c + ε) (add_mul_sq_le_add hε d)).comp
        (morseCellComparison φ k hk (mul_sq_nonneg hε d)
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf).hom := by
  refine morseCellAttachment_continuousMap_ext φ k hk (mul_sq_nonneg hε d)
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ContinuousMap.curry_apply, stageBHomotopy_morseCellAttachmentIncl]
    refine Subtype.ext ?_
    rw [ContinuousMap.comp_apply, coe_sublevelInclusion_apply, coe_sublevelInclusion_apply,
      coe_morseCellComparison_morseCellAttachmentIncl]
  · rw [ContinuousMap.curry_apply, stageBHomotopy,
      morseCellAttachmentProdDesc_morseCellAttachmentCell, stageBMap_one]
    rfl

include hF₀ hF₁ hFS in
/-- **The comparison map at width `ε` after the width-change map is the comparison map at width
`εd²`, up to homotopy.** The composite `Φ ∘ W` is homotopic to `Φ'`, followed by the inclusion of
`M_{c+εd²}` into `M_{c+ε}`, relative to the points of the lower sublevel `M_{c-ε}`: first by the
homotopy `F` from `r` to the identity, applied to the lower sublevel and to the annuli of the
cells, then by a straight-line homotopy of the radial profiles of the cells. -/
private theorem homotopicRel_morseCellComparison_comp_widthChangeMap :
    ((morseCellComparison φ k hk hε hdisc hf).hom.comp
        (widthChangeMap φ k hk hε hdisc hf d r hr).hom).HomotopicRel
      ((sublevelInclusion f (c + ε * (d : ℝ) ^ 2) (c + ε) (add_mul_sq_le_add hε d)).comp
        (morseCellComparison φ k hk (mul_sq_nonneg hε d) (negativeDisc_mul_sq_subset φ k hε hdisc d)
          hf).hom)
      (morseCellAttachmentIncl φ k hk (mul_sq_nonneg hε d)
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf '' {x | f x ≤ c - ε}) :=
  ⟨((morseCellAttachmentHomotopyRel φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf _ _ fun t x hx ↦ by
        rw [stageAHomotopy_morseCellAttachmentIncl, stageAHomotopy_morseCellAttachmentIncl]
        refine Subtype.ext ?_
        rw [coe_sublevelInclusion_apply, coe_sublevelInclusion_apply, hFS t x hx,
          hFS 0 x hx]).cast
    (stageAHomotopy_zero φ k hk hε hdisc hf d r hr F hF₀ hFS)
    (stageAHomotopy_one φ k hk hε hdisc hf d F hF₁ hFS)).trans
    ((morseCellAttachmentHomotopyRel φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf _ _ fun t x _ ↦ by
        rw [stageBHomotopy_morseCellAttachmentIncl, stageBHomotopy_morseCellAttachmentIncl]).cast
    rfl (stageBHomotopy_one φ k hk hε hdisc hf d))⟩

include hR hF₀ hF₁ hFS in
/-- **`g₀` is a right homotopy inverse of the comparison map at width `ε`.** Given a homotopy from
`Φ' ∘ g` to the identity relative to the image of the comparison map `Φ'` at width `εd²`, and a
homotopy from `R` to the identity relative to `M_{c+εd²}`, the composite `Φ ∘ g₀` is homotopic to
the identity of `M_{c+ε}` relative to the lower sublevel `M_{c-ε}`:
`Φ ∘ W ∘ g ∘ R ≃ Φ' ∘ g ∘ R ≃ R ≃ id`. -/
private theorem homotopicRel_morseCellComparison_comp_widthChangeInverse
    (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hg : LeftInverse g (morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
    (hgΦ : ((morseCellComparison φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf).hom.comp g).HomotopicRel
        (ContinuousMap.id _) (range (morseCellComparison φ k hk (mul_sq_nonneg hε d)
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)))
    (hRh : ((sublevelInclusion f (c + ε * (d : ℝ) ^ 2) (c + ε) (add_mul_sq_le_add hε d)).comp
      R).HomotopicRel (ContinuousMap.id _) {x | f x ≤ c + ε * (d : ℝ) ^ 2}) :
    ((morseCellComparison φ k hk hε hdisc hf).hom.comp
        (widthChangeInverse φ k hk hε hdisc hf d r hr R g)).HomotopicRel (ContinuousMap.id _)
      {x | f x ≤ c - ε} := by
  -- Each point `x` of the lower sublevel is fixed by `R` and lies in `M_{c-εd²}`.
  have hRx (x : {x | f x ≤ c + ε}) (hx : f x ≤ c - ε) :
      R x = ⟨x, (hx.trans (sub_le_sub_mul_sq hε d)).trans (by nlinarith [mul_sq_nonneg hε d])⟩ :=
    Subtype.ext (hR x ((hx.trans (sub_le_sub_mul_sq hε d)).trans
      (by nlinarith [mul_sq_nonneg hε d])))
  have h₁ := ContinuousMap.HomotopicRel.precomp
    (homotopicRel_morseCellComparison_comp_widthChangeMap φ k hk hε hdisc hf d r hr F hF₀ hF₁ hFS)
    (g.comp R)
  have h₂ := (hgΦ.precomp R).comp_continuousMap
    (sublevelInclusion f (c + ε * (d : ℝ) ^ 2) (c + ε) (add_mul_sq_le_add hε d))
  have hsub₁ : {x : {x | f x ≤ c + ε} | f x ≤ c - ε} ⊆ (g.comp R) ⁻¹'
      (morseCellAttachmentIncl φ k hk (mul_sq_nonneg hε d)
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf '' {x | f x ≤ c - ε}) := by
    intro x hx
    refine ⟨⟨x, (show f x ≤ c - ε from hx).trans (sub_le_sub_mul_sq hε d)⟩, hx, ?_⟩
    rw [ContinuousMap.comp_apply, hRx x hx,
      leftInverse_apply_of_le φ k hk hε hdisc hf d g hg _ (hx.trans (sub_le_sub_mul_sq hε d))]
  have hsub₂ : {x : {x | f x ≤ c + ε} | f x ≤ c - ε} ⊆ R ⁻¹'
      range (morseCellComparison φ k hk (mul_sq_nonneg hε d)
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf) := by
    intro x hx
    refine ⟨morseCellAttachmentIncl φ k hk (mul_sq_nonneg hε d)
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
        ⟨x, (show f x ≤ c - ε from hx).trans (sub_le_sub_mul_sq hε d)⟩, ?_⟩
    rw [hRx x hx]
    exact Subtype.ext (coe_morseCellComparison_morseCellAttachmentIncl _ _ _ _ _ _ _)
  have hsub₃ : {x : {x | f x ≤ c + ε} | f x ≤ c - ε} ⊆ {x | f x ≤ c + ε * (d : ℝ) ^ 2} :=
    fun x hx ↦ ((show f x ≤ c - ε from hx).trans (sub_le_sub_mul_sq hε d)).trans
      (by nlinarith [mul_sq_nonneg hε d])
  exact (h₁.mono hsub₁).trans ((h₂.mono hsub₂).trans (hRh.mono hsub₃))

end WidthChange

section Smooth

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [Iₘ.Boundaryless] [IsManifold Iₘ ∞ M] [T2Space M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

omit [FiniteDimensional ℝ E] [Iₘ.Boundaryless] [IsManifold Iₘ ∞ M] [T2Space M] in
/-- In a compact band `f⁻¹[a, b]` whose critical points lie in normal-form charts at the level `c`,
a narrower band avoiding the level `c` contains no critical point. -/
private theorem mfderiv_ne_zero_of_apply_ne
    {ψ : ι → PartialDiffeomorph Iₘ 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞}
    {k : ι → ℕ}
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    {a b : ℝ} (hcrit : criticalPoints Iₘ f ∩ f ⁻¹' Icc a b ⊆ ⋃ i, (ψ i).source) {x : M}
    (ha : a ≤ f x) (hb : f x ≤ b) (hc : f x ≠ c) : mfderiv Iₘ 𝓘(ℝ) f x ≠ 0 := fun h0 ↦ by
  have hx : x ∈ criticalPoints Iₘ f := mem_criticalPoints_iff_mfderiv_eq_zero.2 h0
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcrit ⟨hx, ha, hb⟩)
  exact hc (eq_of_mem_criticalPoints_of_mem_source (hf i) hi hx)

omit [FiniteDimensional ℝ E] [Iₘ.Boundaryless] [IsManifold Iₘ ∞ M] [T2Space M] in
/-- For charts whose targets contain the closed negative-coordinate disc of radius `√ε`, some
`0 < d < 1` makes the closed ball of radius `√(2εd²)` lie in every target. -/
private theorem exists_closedBall_sqrt_two_mul_mul_sq_subset [Finite ι]
    (ψ : ι → PartialDiffeomorph Iₘ 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (k : ι → ℕ) (hε : 0 < ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ i).target) :
    ∃ d : I, 0 < (d : ℝ) ∧ (d : ℝ) < 1 ∧
      ∀ i, closedBall 0 √(2 * (ε * (d : ℝ) ^ 2)) ⊆ (ψ i).target := by
  -- A common closed ball of radius `δ` about `0` lies in every chart target.
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0,
      closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ ⋂ i, (ψ i).target :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_iInter_of_finite fun i ↦
      (ψ i).open_target).mem_nhds (mem_iInter.2 fun i ↦
        hdisc i ⟨mem_closedBall_self (Real.sqrt_nonneg _), fun _ _ ↦ rfl⟩))
  have h2ε : 0 < √(2 * ε) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨min 2⁻¹ (δ / √(2 * ε)), le_min (by norm_num) (by positivity),
    (min_le_left _ _).trans (by norm_num)⟩, lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), fun i ↦ ?_⟩
  refine (closedBall_subset_closedBall ?_).trans (hδt.trans (iInter_subset _ i))
  rw [← mul_assoc, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (le_min (by norm_num)
    (by positivity)), ← le_div_iff₀' h2ε]
  exact min_le_right _ _

/-- **The handle-to-cell comparison is a homotopy equivalence relative to the lower sublevel, at
every admissible width.** Let `f` be smooth and let `ψ i` be finitely many charts with pairwise
disjoint sources, in which `f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`, and whose targets contain
the closed negative-coordinate disc of radius `√ε`. If the band `f⁻¹[c - ε, c + ε]` is compact and
its critical points lie in the charts, then the comparison map
`Φ : M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}` has a homotopy inverse `g` which is the identity on the
lower sublevel `M_{c-ε}`, with `g ∘ Φ` and `Φ ∘ g` homotopic to the identities relative to
`M_{c-ε}`.

Unlike `TauCeti.exists_morseCellAttachment_deformation`, the charts need not contain the closed
ball of radius `√(2ε)`, which no chart does when a critical point on the level has positive index
and `f > c - 2ε` everywhere. In exchange, the conclusion is a homotopy equivalence relative to
`M_{c-ε}`, not a strong deformation retraction of `M_{c+ε}` onto the image of `Φ`. -/
theorem exists_morseCellAttachment_homotopyEquiv [Finite ι] (hfs : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph Iₘ 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ g : C({x | f x ≤ c + ε}, morseCellAttachment (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk
        hε.le hdisc hf),
      (∀ x : {x | f x ≤ c - ε}, g (sublevelInclusion f (c - ε) (c + ε) (by linarith) x) =
        morseCellAttachmentIncl (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc hf x) ∧
      (g.comp (morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc
        hf).hom).HomotopicRel (ContinuousMap.id _)
          (range (morseCellAttachmentIncl (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc
            hf)) ∧
      ((morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc hf).hom.comp
        g).HomotopicRel (ContinuousMap.id _) {x | f x ≤ c - ε} := by
  set φ := fun i ↦ (ψ i).toOpenPartialHomeomorph
  obtain ⟨d, hd₀, hd₁, hball⟩ := exists_closedBall_sqrt_two_mul_mul_sq_subset ψ k hε hdisc
  have hεd : 0 < ε * (d : ℝ) ^ 2 := by positivity
  have hle := mul_sq_le hε.le d
  -- Milnor's cell attachment theorem at the width `εd²`.
  obtain ⟨g, hg, ⟨G⟩⟩ := exists_morseCellAttachment_deformation hfs ψ hψ k hk hεd hball hf
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
      (preimage_mono (Icc_subset_Icc (by linarith) (by linarith))))
    ((inter_subset_inter_right _ (preimage_mono (Icc_subset_Icc (by linarith)
      (by linarith)))).trans hcrit)
  -- Retractions across the two critical-free bands `f⁻¹[c - ε, c - εd²]` and
  -- `f⁻¹[c + εd², c + ε]`.
  obtain ⟨r, hr, ⟨F⟩⟩ := exists_sublevelDeformation hfs (sub_le_sub_mul_sq hε.le d)
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
      (preimage_mono (Icc_subset_Icc le_rfl (by linarith))))
    fun x ha hb ↦ mfderiv_ne_zero_of_apply_ne hf hcrit ha (hb.trans (by linarith))
      (by intro h; linarith)
  obtain ⟨R, hR, ⟨G'⟩⟩ := exists_sublevelDeformation hfs (add_mul_sq_le_add hε.le d)
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
      (preimage_mono (Icc_subset_Icc (by linarith) le_rfl)))
    fun x ha hb ↦ mfderiv_ne_zero_of_apply_ne hf hcrit (by linarith) hb (by intro h; linarith)
  have hr' : ∀ x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}, f x ≤ c - ε → (r x : M) = x := fun x hx ↦ by
    have hx' : sublevelInclusion f (c - ε) (c - ε * (d : ℝ) ^ 2) (sub_le_sub_mul_sq hε.le d)
        ⟨x, hx⟩ = x := Subtype.ext (coe_sublevelInclusion_apply _ _ _)
    rw [← hx', hr]
    exact (coe_sublevelInclusion_apply _ _ _).symm
  have hR' : ∀ x : {x | f x ≤ c + ε}, f x ≤ c + ε * (d : ℝ) ^ 2 → (R x : M) = x := fun x hx ↦ by
    have hx' : sublevelInclusion f (c + ε * (d : ℝ) ^ 2) (c + ε) (add_mul_sq_le_add hε.le d)
        ⟨x, hx⟩ = x := Subtype.ext (coe_sublevelInclusion_apply _ _ _)
    rw [← hx', hR]
    exact (coe_sublevelInclusion_apply _ _ _).symm
  refine ⟨widthChangeInverse φ k hk hε.le hdisc hf d r hr' R g,
    widthChangeInverse_sublevelInclusion φ k hk hε.le hdisc hf d r hr' R hR' g hg,
    homotopicRel_widthChangeInverse_comp_morseCellComparison φ k hk hε.le hdisc hf d r hr' R hR'
      hd₀ hd₁ g hg,
    homotopicRel_morseCellComparison_comp_widthChangeInverse φ k hk hε.le hdisc hf d r hr' R hR'
      F.toContinuousMap (fun x ↦ ?_) (fun x ↦ F.apply_one x) (fun t x hx ↦ ?_) g hg ⟨G.symm⟩
      ⟨G'⟩⟩
  · rw [ContinuousMap.HomotopyWith.coe_toContinuousMap, F.apply_zero, ContinuousMap.comp_apply,
      coe_sublevelInclusion_apply]
  · rw [ContinuousMap.HomotopyWith.coe_toContinuousMap, F.eq_fst t hx, ContinuousMap.comp_apply,
      coe_sublevelInclusion_apply, hr' x hx]

end Smooth

end TauCeti
