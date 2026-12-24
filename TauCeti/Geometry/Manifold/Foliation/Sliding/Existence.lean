/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.EndpointMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Existence of slidings

Every leafwise path `γ` from a point `ι₀ z₀` to an interior point `ι₁ z₁` of a transversal
`ι₁ : N₁ → M` has a sliding from `ι₀` to `ι₁` (`TauCeti.Foliation.exists_isSliding`), as soon as
`ι₀` is continuous near `z₀`. Together with the uniqueness of the endpoint germ
(`TauCeti.Foliation.IsSliding.germ_eq_of_isSliding`), this attaches a holonomy germ to every
leafwise path between transversals.

The sliding is built along `γ` itself, without reparametrizing it. Cover `γ` by foliation charts.
In a chart `φ`, a path whose transverse coordinate is the constant `w` and whose horizontal
coordinate is a `C¹` curve `p` is leafwise. Suppose the paths `Γ z` already follow `γ` up to a
time `b`, and `γ` stays in `φ` on a time interval `[a, b']` with `a < b ≤ b'`. Then each `Γ z`
stays in the plaque of `Γ z a` on `[a, b]`, and in flat coordinates its horizontal coordinate can
be moved, by a convex combination with a smooth cutoff, onto the horizontal coordinate of `γ`;
the cutoff keeps the paths `C¹` across the time where the formula changes. This extends the family
along `γ` in finitely many steps. In the last step the chart is adapted to `ι₁`, so that the
horizontal coordinate of `γ` at time `1` is `0` and every path of the family ends on `ι₁`.

## Main results

* `TauCeti.Foliation.exists_isSliding`: a leafwise path from `ι₀ z₀` to an interior point of a
  transversal `ι₁` slides from `ι₀` to `ι₁`.
* `TauCeti.Foliation.exists_isSliding_isLocalDiffeomorphOn`: between boundaryless transversals of
  a foliated Hausdorff σ-compact manifold, the endpoint map of such a sliding is a local
  diffeomorphism.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2,
  arXiv:math/0504095v2, p. 8.
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 2.
-/

public section

noncomputable section

open Filter Module Set
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
  {N₀ : Type*} [TopologicalSpace N₀] {ι₀ : N₀ → M} {z₀ : N₀} {γ : ℝ → M}

/-! ### Smooth cutoffs and clamps of the time parameter -/

/-- A smooth function of the time, `0` up to `u` and `1` from `v` on. -/
private def cutoff (u v t : ℝ) : ℝ :=
  Real.smoothTransition ((t - u) / (v - u))

private theorem contDiff_cutoff (u v : ℝ) : ContDiff ℝ 1 (cutoff u v) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem cutoff_of_le {u v t : ℝ} (huv : u < v) (ht : t ≤ u) : cutoff u v t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem cutoff_of_ge {u v t : ℝ} (huv : u < v) (ht : v ≤ t) : cutoff u v t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

private theorem cutoff_mem_Icc (u v t : ℝ) : cutoff u v t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A smooth function of the time which is the identity up to `σ` and stays in `[σ, σ + ε]`
afterwards; it stops a path shortly after the time `σ`. -/
private theorem exists_clamp (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ 1 ρ ∧ (∀ t ≤ σ, ρ t = t) ∧ ∀ t, σ ≤ t → ρ t ∈ Icc σ (σ + ε) := by
  have hσ : σ < σ + ε := lt_add_of_pos_right σ hε
  refine ⟨fun t ↦ σ + (t - σ) * (1 - cutoff σ (σ + ε) t),
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (contDiff_const.sub (contDiff_cutoff _ _))),
    fun t ht ↦ by simp [cutoff_of_le hσ ht], fun t ht ↦ ?_⟩
  have h₀ := cutoff_mem_Icc σ (σ + ε) t
  rcases le_or_gt t (σ + ε) with htε | htε
  · refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h₀.2)), ?_⟩
    have : (t - σ) * (1 - cutoff σ (σ + ε) t) ≤ (t - σ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [h₀.1]) (sub_nonneg.2 ht)
    linarith
  · simp only [cutoff_of_ge hσ htε.le, sub_self, mul_zero, add_zero]
    exact ⟨le_rfl, hσ.le⟩

/-- A clamp at `σ` maps `[a, 1]` into `[a, σ + ε]` for `a ≤ σ`. -/
private theorem mapsTo_clamp {σ ε : ℝ} {ρ : ℝ → ℝ} (hρ₁ : ∀ t ≤ σ, ρ t = t)
    (hρ₂ : ∀ t, σ ≤ t → ρ t ∈ Icc σ (σ + ε)) {a : ℝ} (ha : a ≤ σ) :
    MapsTo ρ (Icc a 1) (Icc a (σ + ε)) := fun t ht ↦ by
  rcases le_total t σ with h | h
  · have hσ' := (hρ₂ σ le_rfl).2
    rw [hρ₁ σ le_rfl] at hσ'
    rw [hρ₁ t h]
    exact ⟨ht.1, by linarith⟩
  · exact ⟨ha.trans (hρ₂ t h).1, (hρ₂ t h).2⟩

/-! ### Leafwise curves near a time -/

variable (F) in
/-- A curve is leafwise at the time `t` if it is `C¹` within `[0, 1]` at `t`, with velocity
within `[0, 1]` tangent to `F` there. A curve is leafwise at every time of `[0, 1]` exactly when it
is a leafwise path. -/
private def LeafwiseAt (c : ℝ → M) (t : ℝ) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ, ℝ) I 1 c (Icc 0 1) t ∧
    curveVelocityWithin I c (Icc 0 1) t ∈ F.distribution (c t)

private theorem LeafwiseAt.congr {c c' : ℝ → M} {t : ℝ} (h : LeafwiseAt F c t)
    (hc : c' =ᶠ[𝓝 t] c) : LeafwiseAt F c' t := by
  have ht : c' t = c t := hc.self_of_nhds
  have hc' : c' =ᶠ[𝓝[Icc 0 1] t] c := nhdsWithin_le_nhds hc
  refine ⟨h.1.congr_of_eventuallyEq hc' ht, ?_⟩
  rw [hc'.curveVelocityWithin_eq (I := I) ht, ht]
  exact h.2

private theorem IsLeafwisePath.leafwiseAt {c : ℝ → M} (hc : F.IsLeafwisePath c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : LeafwiseAt F c t :=
  ⟨hc.contMDiffOn t ht, hc.curveVelocityWithin_mem ht⟩

private theorem isLeafwisePath_of_leafwiseAt {c : ℝ → M}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, LeafwiseAt F c t) : F.IsLeafwisePath c :=
  .of_contMDiffOn (fun t ht ↦ (h t ht).1) fun t ht ↦ (h t ht).2

/-- A curve with constant transverse coordinate and `C¹` horizontal coordinate in a foliation chart
is leafwise. -/
private theorem IsFoliationChart.leafwiseAt_symm_comp_mk
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m)
    {p : ℝ → P} {w : Q} {t : ℝ} (hp : ContDiffWithinAt ℝ 1 p (Icc 0 1) t)
    (ht : t ∈ Icc (0 : ℝ) 1) (hpt : (p t, w) ∈ φ.target) :
    LeafwiseAt F (fun u ↦ φ.symm (p u, w)) t :=
  ⟨((φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hpt)).of_le hm).comp_contMDiffWithinAt
      t (hp.prodMk contDiffWithinAt_const).contMDiffWithinAt,
    hφ.curveVelocityWithin_symm_comp_mk_mem (zero_lt_one.trans_le hm).ne'
      (hp.differentiableWithinAt one_ne_zero) (uniqueDiffOn_Icc zero_lt_one t ht) hpt⟩

/-- The horizontal coordinate in a chart of a curve that is `C¹` within `s` at `t` is `C¹` within
`s` at `t`. -/
private theorem contDiffWithinAt_fst_comp {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hm : 1 ≤ m) {c : ℝ → M} {s : Set ℝ} {t : ℝ} (hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) I 1 c s t)
    (ht : c t ∈ φ.source) : ContDiffWithinAt ℝ 1 (fun u ↦ (φ (c u)).1) s t :=
  (contMDiffWithinAt_iff_contDiffWithinAt.1
    (((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds ht)).of_le hm).comp_contMDiffWithinAt
      t hc)).fst

/-! ### Blending a family into a chart -/

/-- The path `c` up to the time `a`, then in the chart `φ` the path in the plaque of `c a` whose
horizontal coordinate moves, between the times `(2a + b) / 3` and `(a + 2b) / 3`, from that of `c`
to `x`. -/
private def blendPath (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) (a b : ℝ) (x : ℝ → P)
    (c : ℝ → M) (t : ℝ) : M :=
  if t ≤ a then c t else
    φ.symm ((1 - cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) t) • (φ (c (max a (min t b)))).1 +
      cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) t • x t, (φ (c a)).2)

section blendPath

variable {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} {a b : ℝ} {x : ℝ → P} {c : ℝ → M}

private theorem blendPath_of_le {t : ℝ} (ht : t ≤ a) : blendPath φ a b x c t = c t := by
  simp [blendPath, ht]

private theorem blendPath_of_lt {t : ℝ} (ht : a < t) :
    blendPath φ a b x c t =
      φ.symm ((1 - cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) t) • (φ (c (max a (min t b)))).1 +
        cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) t • x t, (φ (c a)).2) := by
  simp [blendPath, ht.not_ge]

private theorem blendPath_of_lt_of_le (hab : a < b) {t : ℝ} (ht : a < t)
    (ht' : (a + 2 * b) / 3 ≤ t) : blendPath φ a b x c t = φ.symm (x t, (φ (c a)).2) := by
  rw [blendPath_of_lt ht, cutoff_of_ge (by linarith) ht']
  simp

/-- The point of the blended path, in flat coordinates, lies in the target of the chart. -/
private theorem blendPath_mem_target (hφ : F.IsFoliationChart φ) (hab : a ≤ b)
    (hc : MapsTo c (Icc a b) φ.source) {w : Q} (hx : ∀ t ∈ Icc a 1, (x t, w) ∈ φ.target)
    {t : ℝ} (ht : t ∈ Icc a 1) :
    ((1 - cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) t) • (φ (c (max a (min t b)))).1 +
      cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) t • x t, (φ (c a)).2) ∈ φ.target := by
  obtain ⟨A, B, hA, htarget⟩ := hφ.exists_target_eq_prod
  have hy := φ.map_source (hc ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ :
    c (max a (min t b)) ∈ φ.source)
  have hxt := hx t ht
  have hca := φ.map_source (hc ⟨le_rfl, hab⟩)
  rw [htarget] at hy hxt hca ⊢
  have hβ := cutoff_mem_Icc ((2 * a + b) / 3) ((a + 2 * b) / 3) t
  exact ⟨hA hy.1 hxt.1 (sub_nonneg.2 hβ.2) hβ.1 (sub_add_cancel 1 _), hca.2⟩

/-- Before the cutoff starts, the blended path is the original path. -/
private theorem blendPath_eq_of_le (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) (ha : 0 ≤ a)
    (hb : b ≤ 1) (hc : F.IsLeafwisePath c) (hcs : MapsTo c (Icc a b) φ.source)
    {t : ℝ} (ht : t ≤ (2 * a + b) / 3) : blendPath φ a b x c t = c t := by
  rcases le_or_gt t a with h | h
  · exact blendPath_of_le h
  have htb : t ≤ b := by linarith
  have hab' : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl htb
  have hw := hφ.snd_eq_of_isLeafwisePath hm hc (Icc_subset_Icc ha (htb.trans hb))
    (hcs.mono_left hab') h.le
  rw [blendPath_of_lt h, cutoff_of_le (by linarith) ht, max_eq_right (le_min h.le (h.le.trans htb)),
    min_eq_left htb, hw]
  simpa using φ.left_inv (hcs ⟨h.le, htb⟩)

/-- The blended path of a leafwise path is a leafwise path. -/
private theorem isLeafwisePath_blendPath (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hc : F.IsLeafwisePath c) (hcs : MapsTo c (Icc a b) φ.source)
    (hx : ∀ t ∈ Ioc a 1, ContDiffWithinAt ℝ 1 x (Icc 0 1) t) {w : Q}
    (hxw : ∀ t ∈ Icc a 1, (x t, w) ∈ φ.target) :
    F.IsLeafwisePath (blendPath φ a b x c) := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  refine isLeafwisePath_of_leafwiseAt fun t ht ↦ ?_
  rcases lt_or_ge t ((2 * a + b) / 3) with h₁ | h₁
  · -- Before the cutoff starts, the blended path is `c`.
    refine (hc.leafwiseAt ht).congr ?_
    filter_upwards [Iio_mem_nhds h₁] with u hu
    exact blendPath_eq_of_le hφ hm0 ha hb hc hcs hu.le
  have hat : a < t := by linarith
  have hmem := blendPath_mem_target hφ hab.le hcs hxw ⟨hat.le, ht.2⟩
  rcases lt_or_ge t b with h₂ | h₂
  · -- Inside `(a, b)`, the horizontal coordinate is a convex combination of `C¹` curves.
    have hy : ContDiffWithinAt ℝ 1 (fun u ↦ (φ (c (max a (min u b)))).1) (Icc 0 1) t := by
      refine (contDiffWithinAt_fst_comp hm (hc.contMDiffOn t ht)
        (hcs ⟨hat.le, h₂.le⟩)).congr_of_eventuallyEq (nhdsWithin_le_nhds ?_)
        (by rw [min_eq_left h₂.le, max_eq_right hat.le])
      filter_upwards [Ioo_mem_nhds hat h₂] with u hu
      rw [min_eq_left hu.2.le, max_eq_right hu.1.le]
    have hβ := (contDiff_cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3)).contDiffWithinAt (s := Icc 0 1)
      (x := t)
    refine (hφ.leafwiseAt_symm_comp_mk hm (((contDiffWithinAt_const.sub hβ).smul hy).add
      (hβ.smul (hx t ⟨hat, ht.2⟩))) ht hmem).congr ?_
    filter_upwards [Ioi_mem_nhds hat] with u hu
    exact blendPath_of_lt hu
  · -- After the cutoff ends, the horizontal coordinate is `x`.
    rw [show cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) t = 1 from cutoff_of_ge (by linarith)
      (by linarith)] at hmem
    simp only [sub_self, zero_smul, one_smul, zero_add] at hmem
    refine (hφ.leafwiseAt_symm_comp_mk hm (hx t ⟨hat, ht.2⟩) ht hmem).congr ?_
    filter_upwards [Ioi_mem_nhds (show (a + 2 * b) / 3 < t by linarith)] with u hu
    exact blendPath_of_lt_of_le hab (by linarith [mem_Ioi.1 hu]) hu.le

/-- If the horizontal coordinate `x` continues that of `c` on `[a, b]`, then after the time `a`
the blended path is the path in the plaque of `c a` with horizontal coordinate `x`. -/
private theorem blendPath_eq_symm (hab : a < b) (hcs : MapsTo c (Icc a b) φ.source)
    (hxeq : ∀ t ∈ Icc a b, x t = (φ (c t)).1) {t : ℝ} (ht : a ≤ t) :
    blendPath φ a b x c t = φ.symm (x t, (φ (c a)).2) := by
  rcases ht.eq_or_lt with rfl | hat
  · rw [blendPath_of_le le_rfl, hxeq a ⟨le_rfl, hab.le⟩, Prod.mk.eta]
    exact (φ.left_inv (hcs ⟨le_rfl, hab.le⟩)).symm
  rw [blendPath_of_lt hat]
  congr 2
  rcases le_or_gt t b with htb | htb
  · rw [max_eq_right (le_min hat.le (hat.le.trans htb)), min_eq_left htb,
      ← hxeq t ⟨hat.le, htb⟩, ← add_smul, sub_add_cancel, one_smul]
  · rw [cutoff_of_ge (by linarith) (by linarith), sub_self, zero_smul, one_smul, zero_add]

end blendPath

/-- Blending a jointly continuous family of leafwise paths that stay in the chart on `[a, b]`
gives a jointly continuous family. -/
private theorem continuousOn_blendPath {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {x : ℝ → P} {V : Set N₀} {Γ : N₀ → ℝ → M} (hV : IsOpen V)
    (hΓ : ContinuousOn (Function.uncurry Γ) (V ×ˢ Icc 0 1))
    (hl : ∀ z ∈ V, F.IsLeafwisePath (Γ z)) (hsrc : ∀ z ∈ V, MapsTo (Γ z) (Icc a b) φ.source)
    (hx : ∀ t ∈ Ioc a 1, ContinuousWithinAt x (Icc 0 1) t) {w : Q}
    (hxw : ∀ t ∈ Icc a 1, (x t, w) ∈ φ.target) :
    ContinuousOn (Function.uncurry fun z ↦ blendPath φ a b x (Γ z)) (V ×ˢ Icc 0 1) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have hIab : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  rcases lt_or_ge t ((2 * a + b) / 3) with h | h
  · -- Before the cutoff starts, the family is `Γ`.
    have he : (Function.uncurry fun z ↦ blendPath φ a b x (Γ z)) =ᶠ[𝓝 (z, t)]
        Function.uncurry Γ := by
      filter_upwards [prod_mem_nhds (hV.mem_nhds hz) (Iio_mem_nhds h)] with q hq
      exact blendPath_eq_of_le hφ hm ha hb (hl _ hq.1) (hsrc _ hq.1) (le_of_lt hq.2)
    exact (hΓ (z, t) ⟨hz, ht⟩).congr_of_eventuallyEq (nhdsWithin_le_nhds he) he.self_of_nhds
  -- After the time `a`, the family is given in the chart by a continuous formula.
  have hat : a < t := by linarith
  have he : (Function.uncurry fun z ↦ blendPath φ a b x (Γ z)) =ᶠ[𝓝 (z, t)] fun q ↦
      φ.symm ((1 - cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) q.2) •
        (φ (Γ q.1 (max a (min q.2 b)))).1 + cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) q.2 • x q.2,
        (φ (Γ q.1 a)).2) := by
    filter_upwards [prod_mem_nhds univ_mem (Ioi_mem_nhds hat)] with q hq
    exact blendPath_of_lt hq.2
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (nhdsWithin_le_nhds he) he.self_of_nhds
  refine ContinuousAt.comp_continuousWithinAt (x := (z, t)) (s := V ×ˢ Icc 0 1)
    (f := fun q : N₀ × ℝ ↦ ((1 - cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) q.2) •
      (φ (Γ q.1 (max a (min q.2 b)))).1 + cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3) q.2 • x q.2,
      (φ (Γ q.1 a)).2))
    (φ.symm.continuousAt (blendPath_mem_target hφ hab.le (hsrc z hz) hxw ⟨hat.le, ht.2⟩)) ?_
  have hmem (u : ℝ) : max a (min u b) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  -- The chart coordinates of the paths at the times `max a (min u b)` and `a`.
  have hchart (f : ℝ → ℝ) (hf : Continuous f) (hfm : ∀ u, f u ∈ Icc a b) :
      ContinuousWithinAt (fun q : N₀ × ℝ ↦ φ (Γ q.1 (f q.2))) (V ×ˢ Icc 0 1) (z, t) :=
    have hmaps : MapsTo (fun q : N₀ × ℝ ↦ (q.1, f q.2)) (V ×ˢ Icc 0 1) (V ×ˢ Icc 0 1) :=
      fun q hq ↦ ⟨hq.1, hIab (hfm q.2)⟩
    have hf' : ContinuousWithinAt (fun q : N₀ × ℝ ↦ (q.1, f q.2)) (V ×ˢ Icc 0 1) (z, t) :=
      continuousWithinAt_fst.prodMk (hf.comp continuous_snd).continuousWithinAt
    ContinuousAt.comp_continuousWithinAt (x := (z, t)) (φ.continuousAt (hsrc z hz (hfm t)))
      ((hΓ (z, f t) ⟨hz, hIab (hfm t)⟩).comp_of_eq hf' hmaps rfl)
  have hβ := ((contDiff_cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3)).continuous.comp
    continuous_snd).continuousWithinAt (s := V ×ˢ Icc 0 1) (x := (z, t))
  have hxq : ContinuousWithinAt (fun q : N₀ × ℝ ↦ x q.2) (V ×ˢ Icc 0 1) (z, t) :=
    (hx t ⟨hat, ht.2⟩).comp continuousWithinAt_snd mapsTo_snd_prod
  exact (((continuousWithinAt_const.sub hβ).smul (hchart _ (by fun_prop) hmem).fst).add
    (hβ.smul hxq)).prodMk (hchart (fun _ ↦ a) continuous_const fun _ ↦ ⟨le_rfl, hab.le⟩).snd

/-- **Blending a family into a chart.** Let `Γ` be a jointly continuous family of leafwise paths
starting on `ι₀`, whose base path lies in the foliation chart `φ` on `[a, b]`, and let `x` be a
horizontal coordinate, `C¹` after the time `a`, which together with the transverse coordinate of
`Γ z₀ a` stays in the chart on `[a, 1]`. Then over a smaller neighbourhood of `z₀` the blended
paths form such a family, and the paths of `Γ` stay in the chart on `[a, b]`. -/
private theorem exists_isSliding_id_blendPath
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m)
    {U : Set N₀} {Γ : N₀ → ℝ → M} (hs : F.IsSliding ι₀ id (Γ z₀) z₀ U Γ fun z ↦ Γ z 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hsrc : MapsTo (Γ z₀) (Icc a b) φ.source)
    {x : ℝ → P} (hx : ∀ t ∈ Ioc a 1, ContDiffWithinAt ℝ 1 x (Icc 0 1) t)
    (hxw : ∀ t ∈ Icc a 1, (x t, (φ (Γ z₀ a)).2) ∈ φ.target) :
    ∃ V, V ⊆ U ∧ (∀ z ∈ V, MapsTo (Γ z) (Icc a b) φ.source) ∧
      F.IsSliding ι₀ id (blendPath φ a b x (Γ z₀)) z₀ V (fun z ↦ blendPath φ a b x (Γ z))
        fun z ↦ blendPath φ a b x (Γ z) 1 := by
  obtain ⟨V, hV, hVo, hz₀V⟩ := eventually_nhds_iff.1
    ((hs.eventually_forall_mem isCompact_Icc (Icc_subset_Icc ha hb) φ.open_source hsrc).and
      (hs.isOpen.mem_nhds hs.mem))
  refine ⟨V, fun z hz ↦ (hV z hz).2, fun z hz ↦ (hV z hz).1,
    { isOpen := hVo
      mem := hz₀V
      continuousOn_uncurry := continuousOn_blendPath hφ (zero_lt_one.trans_le hm).ne' ha hab hb
        hVo (hs.continuousOn_uncurry.mono (prod_mono (fun z hz ↦ (hV z hz).2) subset_rfl))
        (fun z hz ↦ hs.isLeafwisePath z (hV z hz).2) (fun z hz ↦ (hV z hz).1)
        (fun t ht ↦ (hx t ht).continuousWithinAt) hxw
      isLeafwisePath := fun z hz ↦ isLeafwisePath_blendPath hφ hm ha hab hb
        (hs.isLeafwisePath z (hV z hz).2) (hV z hz).1 hx hxw
      apply_zero := fun z hz ↦ (blendPath_of_le ha).trans (hs.apply_zero z (hV z hz).2)
      apply_one := fun _ _ ↦ rfl
      eqOn := fun _ _ ↦ rfl }⟩

/-! ### Extending a family along a leafwise path -/

/-- **One step along `γ`.** If the paths of a family follow `γ` up to the time `s`, and `γ` stays
in a foliation chart on `[s₁, s' + ε]` with `s₁ < s ≤ s'`, then the family can be changed so that
its paths follow `γ` up to the time `s'`. -/
private theorem exists_isSliding_id_extend {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) (hγ : F.IsLeafwisePath γ) {s₁ s s' ε : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁s : s₁ < s) (hss' : s ≤ s') (hε : 0 < ε) (hs'ε : s' + ε ≤ 1)
    (hsrc : MapsTo γ (Icc s₁ (s' + ε)) φ.source) {U : Set N₀} {Γ : N₀ → ℝ → M}
    (hs : F.IsSliding ι₀ id (Γ z₀) z₀ U Γ fun z ↦ Γ z 1) (heq : EqOn (Γ z₀) γ (Icc 0 s)) :
    ∃ (V : Set N₀) (Γ' : N₀ → ℝ → M),
      F.IsSliding ι₀ id (Γ' z₀) z₀ V Γ' (fun z ↦ Γ' z 1) ∧ EqOn (Γ' z₀) γ (Icc 0 s') := by
  obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ := exists_clamp s' hε
  have hρm := mapsTo_clamp hρ₁ hρ₂ (hs₁s.le.trans hss')
  have hρ01 : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun t ht ↦
    have h := mapsTo_clamp hρ₁ hρ₂ (hs₁.trans (hs₁s.le.trans hss')) ht
    ⟨h.1, h.2.trans hs'ε⟩
  -- `γ` stays in one plaque of `φ` on `[s₁, s' + ε]`.
  have hw (u : ℝ) (hu : u ∈ Icc s₁ (s' + ε)) : (φ (γ u)).2 = (φ (γ s₁)).2 :=
    (hφ.snd_eq_of_isLeafwisePath (zero_lt_one.trans_le hm).ne' hγ
      (Icc_subset_Icc hs₁ (hu.2.trans hs'ε)) (hsrc.mono_left (Icc_subset_Icc le_rfl hu.2))
      hu.1).symm
  have hΓs₁ : Γ z₀ s₁ = γ s₁ := heq ⟨hs₁, hs₁s.le⟩
  obtain ⟨V, -, hVs, hsl⟩ := exists_isSliding_id_blendPath hφ hm hs hs₁ hs₁s (by linarith)
    (fun t ht ↦ by
      rw [heq ⟨hs₁.trans ht.1, ht.2⟩]
      exact hsrc ⟨ht.1, by linarith [ht.2]⟩)
    (x := fun t ↦ (φ (γ (ρ t))).1)
    (fun t ht ↦ contDiffWithinAt_fst_comp hm
      ((hγ.contMDiffOn _ (hρ01 ⟨hs₁.trans ht.1.le, ht.2⟩)).comp t
        (hρ.contMDiff t).contMDiffWithinAt hρ01) (hsrc (hρm ⟨ht.1.le, ht.2⟩)))
    (fun t ht ↦ by
      rw [hΓs₁, ← hw _ (hρm ht)]
      exact φ.map_source (hsrc (hρm ht)))
  refine ⟨V, fun z ↦ blendPath φ s₁ s (fun t ↦ (φ (γ (ρ t))).1) (Γ z), hsl, fun t ht ↦ ?_⟩
  dsimp only
  rcases le_or_gt t s₁ with h | h
  · rw [blendPath_of_le h]
    exact heq ⟨ht.1, h.trans hs₁s.le⟩
  have hts : t ∈ Icc s₁ (s' + ε) := ⟨h.le, by linarith [ht.2]⟩
  rw [blendPath_eq_symm hs₁s (hVs z₀ hsl.mem) (fun u hu ↦ by rw [hρ₁ u (hu.2.trans hss'),
    heq ⟨hs₁.trans hu.1, hu.2⟩]) h.le, hρ₁ t ht.2, hΓs₁, ← hw t hts, Prod.mk.eta]
  exact φ.left_inv (hsrc hts)

/-- In a foliation chart, translating a `C¹` horizontal curve `x` starting at the horizontal
coordinate of `ι₀ z₀` by the horizontal displacement of `ι₀ z`, in the plaque of `ι₀ z`, gives a
family of leafwise paths starting on `ι₀`, provided the translated curves stay in the chart. -/
private theorem isSliding_id_translate {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) {V : Set N₀} (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hι₀ : ∀ z ∈ V, ContinuousAt ι₀ z ∧ ι₀ z ∈ φ.source) {x : ℝ → P}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffWithinAt ℝ 1 x (Icc 0 1) t) (hx₀ : x 0 = (φ (ι₀ z₀)).1)
    (hmem : ∀ z ∈ V, ∀ t ∈ Icc (0 : ℝ) 1,
      (x t + ((φ (ι₀ z)).1 - (φ (ι₀ z₀)).1), (φ (ι₀ z)).2) ∈ φ.target) :
    F.IsSliding ι₀ id (fun t ↦ φ.symm (x t + ((φ (ι₀ z₀)).1 - (φ (ι₀ z₀)).1), (φ (ι₀ z₀)).2))
      z₀ V (fun z t ↦ φ.symm (x t + ((φ (ι₀ z)).1 - (φ (ι₀ z₀)).1), (φ (ι₀ z)).2))
      fun z ↦ φ.symm (x 1 + ((φ (ι₀ z)).1 - (φ (ι₀ z₀)).1), (φ (ι₀ z)).2) where
  isOpen := hV
  mem := hz₀
  continuousOn_uncurry := by
    have hφι : ContinuousOn (fun z ↦ φ (ι₀ z)) V := fun z hz ↦
      ((φ.continuousAt (hι₀ z hz).2).comp (hι₀ z hz).1).continuousWithinAt
    have hxc : ContinuousOn x (Icc 0 1) := fun t ht ↦ (hx t ht).continuousWithinAt
    exact φ.symm.contMDiffOn.continuousOn.comp
      (((hxc.comp continuousOn_snd mapsTo_snd_prod).add
        (((continuous_fst.comp_continuousOn hφι).sub continuousOn_const).comp continuousOn_fst
          mapsTo_fst_prod)).prodMk
        ((continuous_snd.comp_continuousOn hφι).comp continuousOn_fst mapsTo_fst_prod))
      fun q hq ↦ hmem q.1 hq.1 q.2 hq.2
  isLeafwisePath z hz := isLeafwisePath_of_leafwiseAt fun t ht ↦
    hφ.leafwiseAt_symm_comp_mk hm ((hx t ht).add contDiffWithinAt_const) ht (hmem z hz t ht)
  apply_zero z hz := by
    simp only [hx₀, add_sub_cancel, Prod.mk.eta]
    exact φ.left_inv (hι₀ z hz).2
  apply_one _ _ := rfl
  eqOn _ _ := rfl

/-- Translating the first coordinate of a point `q` of `A × B` within `r / 2` of `x` by the
first-coordinate displacement of another such point `y`, and replacing the second coordinate by that
of `y`, gives a point within `r` of `x`. -/
private theorem dist_translate_lt {A B : Type*} [SeminormedAddCommGroup A] [PseudoMetricSpace B]
    {x y q : A × B} {r : ℝ} (hq : dist q x < r / 2)
    (hy : dist y x < r / 2) : dist (q.1 + (y.1 - x.1), y.2) x < r := by
  rw [Prod.dist_eq] at hq hy ⊢
  have h : dist (q.1 + (y.1 - x.1)) x.1 ≤ dist q.1 x.1 + dist y.1 x.1 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_right_comm]
    exact norm_add_le _ _
  have h₁ := le_max_left (dist q.1 x.1) (dist q.2 x.2)
  have h₂ := le_max_left (dist y.1 x.1) (dist y.2 x.2)
  have h₃ := le_max_right (dist y.1 x.1) (dist y.2 x.2)
  exact max_lt (by linarith) (by linarith [dist_nonneg (x := y.1) (y := x.1)])

/-- **The first step along `γ`.** For a small time `s > 0` there is a family of leafwise paths
starting on `ι₀`, jointly continuous over a neighbourhood of `z₀`, whose base path follows `γ` up
to the time `s`: in a chart about `γ 0`, translate the horizontal coordinate of `γ` by that of the
starting point. -/
private theorem exists_isSliding_id_start {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) (hγ : F.IsLeafwisePath γ)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₀ : γ 0 = ι₀ z₀) (hsrc : γ 0 ∈ φ.source) :
    ∃ s > 0, ∃ (U : Set N₀) (Γ : N₀ → ℝ → M),
      F.IsSliding ι₀ id (Γ z₀) z₀ U Γ (fun z ↦ Γ z 1) ∧ EqOn (Γ z₀) γ (Icc 0 s) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hsrc)
  have hγc : ContinuousWithinAt γ (Icc 0 1) 0 := hγ.continuousOn 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨δ, hδ, hδγ⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem (hγc (φ.open_source.mem_nhds hsrc))
    ((φ.continuousAt hsrc).comp_continuousWithinAt hγc (Metric.ball_mem_nhds _ (half_pos hr))))
  -- On `[0, 2σ]`, `γ` stays in `φ`, near `γ 0` in flat coordinates.
  set σ := min (δ / 3) (1 / 2)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  have hσ1 : 2 * σ ≤ 1 := by linarith [min_le_right (δ / 3) (1 / 2)]
  have hγσ (t : ℝ) (ht : t ∈ Icc 0 (2 * σ)) :
      γ t ∈ φ.source ∧ dist (φ (γ t)) (φ (γ 0)) < r / 2 := by
    have hb : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (δ / 3) (1 / 2)]
    exact hδγ ⟨hb, ht.1, ht.2.trans hσ1⟩
  obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ := exists_clamp σ hσ
  have hρm : MapsTo ρ (Icc 0 1) (Icc 0 (2 * σ)) := by
    simpa [two_mul] using mapsTo_clamp hρ₁ hρ₂ hσ.le
  have hw (u : ℝ) (hu : u ∈ Icc 0 (2 * σ)) : (φ (γ u)).2 = (φ (γ 0)).2 :=
    (hφ.snd_eq_of_isLeafwisePath (zero_lt_one.trans_le hm).ne' hγ
      (Icc_subset_Icc le_rfl (hu.2.trans hσ1)) (fun v hv ↦ (hγσ v ⟨hv.1, hv.2.trans hu.2⟩).1)
      hu.1).symm
  -- Near `z₀`, the starting points lie in `φ`, near `γ 0` in flat coordinates.
  have hsrc₀ : ι₀ z₀ ∈ φ.source := hγ₀ ▸ hsrc
  have hev : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z ∧ ι₀ z ∈ φ.source ∧
      dist (φ (ι₀ z)) (φ (ι₀ z₀)) < r / 2 :=
    h₀.and (Eventually.and (h₀.self_of_nhds.preimage_mem_nhds (φ.open_source.mem_nhds hsrc₀))
      (((φ.continuousAt hsrc₀).comp h₀.self_of_nhds).preimage_mem_nhds
        (Metric.ball_mem_nhds _ (half_pos hr))))
  obtain ⟨V, hV, hVo, hz₀V⟩ := eventually_nhds_iff.1 hev
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffWithinAt ℝ 1 (fun t ↦ (φ (γ (ρ t))).1) (Icc 0 1) t :=
    contDiffWithinAt_fst_comp hm ((hγ.contMDiffOn _ ⟨(hρm ht).1, (hρm ht).2.trans hσ1⟩).comp t
      (hρ.contMDiff t).contMDiffWithinAt fun u hu ↦ ⟨(hρm hu).1, (hρm hu).2.trans hσ1⟩)
      (hγσ _ (hρm ht)).1
  -- The translated curves stay in the ball of radius `r` about `φ (γ 0)`.
  have hmem (z : N₀) (hz : z ∈ V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((φ (γ (ρ t))).1 + ((φ (ι₀ z)).1 - (φ (ι₀ z₀)).1), (φ (ι₀ z)).2) ∈ φ.target := by
    refine hball (Metric.mem_ball.2 ?_)
    rw [hγ₀]
    exact dist_translate_lt (hγ₀ ▸ (hγσ _ (hρm ht)).2) (hV z hz).2.2
  refine ⟨σ, hσ, V,
    fun z t ↦ φ.symm ((φ (γ (ρ t))).1 + ((φ (ι₀ z)).1 - (φ (ι₀ z₀)).1), (φ (ι₀ z)).2),
    isSliding_id_translate hφ hm hVo hz₀V (fun z hz ↦ ⟨(hV z hz).1,
    (hV z hz).2.1⟩) hx (by rw [hρ₁ 0 hσ.le, hγ₀]) hmem, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc 0 (2 * σ) := ⟨ht.1, by linarith [ht.2]⟩
  simp only [hρ₁ t ht.2, sub_self, add_zero]
  rw [← hγ₀, ← hw t ht', Prod.mk.eta]
  exact φ.left_inv (hγσ t ht').1

/-- A Lebesgue number `δ` for the cover of `[0, 1]` by the times at which a continuous curve lies
in the domain of a foliation chart: every time interval of radius `δ` is mapped into the domain of
one foliation chart. -/
private theorem exists_pos_forall_isFoliationChart [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hn : 1 ≤ n) (hP : finrank ℝ P = k)
    (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E) (hγ : ContinuousOn γ (Icc 0 1)) :
    ∃ δ > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) 1,
      F.IsFoliationChart φ ∧ ∀ u ∈ Icc (0 : ℝ) 1, |u - σ| < δ → γ u ∈ φ.source := by
  choose φ _ hφ hφγ _ _ using fun t : ℝ ↦
    F.exists_isFoliationChart (P := P) (Q := Q) (m := 1) le_rfl (by simpa using hn) hP hPQ (γ t)
  choose O hO hOeq using fun t ↦ continuousOn_iff'.1 hγ _ (φ t).open_source
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hO fun t ht ↦ mem_iUnion.2 ⟨t, ((hOeq t).subset ⟨hφγ t, ht⟩).1⟩
  refine ⟨δ, hδ, fun σ hσ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hleb σ hσ
  refine ⟨φ i, hφ i, fun u hu hd ↦ ((hOeq i).symm.subset ⟨hi ?_, hu⟩).1⟩
  rwa [Metric.mem_ball, Real.dist_eq]

/-- **Following `γ` up to any time before `1`.** Cover `γ` by foliation charts and extend the
family of `TauCeti.Foliation.exists_isSliding_id_start` along `γ` in steps shorter than a Lebesgue
number of the cover. -/
private theorem exists_isSliding_id_of_lt_one [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hn : 1 ≤ n) (hP : finrank ℝ P = k)
    (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E) (hγ : F.IsLeafwisePath γ)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (hγ₀ : γ 0 = ι₀ z₀) {s : ℝ} (hs : s < 1) :
    ∃ (U : Set N₀) (Γ : N₀ → ℝ → M),
      F.IsSliding ι₀ id (Γ z₀) z₀ U Γ (fun z ↦ Γ z 1) ∧ EqOn (Γ z₀) γ (Icc 0 s) := by
  obtain ⟨δ, hδ, hchart⟩ := exists_pos_forall_isFoliationChart (F := F) (P := P) (Q := Q) hn hP
    hPQ hγ.continuousOn
  obtain ⟨φ₀, hφ₀, hφ₀γ⟩ := hchart 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨s₀, hs₀, hR₀⟩ := exists_isSliding_id_start hφ₀ le_rfl hγ h₀ hγ₀
    (hφ₀γ 0 (left_mem_Icc.2 zero_le_one) (by simpa using hδ))
  set d := min (δ / 3) (min ((1 - s) / 2) (1 / 2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hdδ : d ≤ δ / 3 := min_le_left _ _
  have hds : d ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : d ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- Each step moves the time up to which the family follows `γ` by `d`, until `1 - d`.
  have hiter (j : ℕ) : ∃ (U : Set N₀) (Γ : N₀ → ℝ → M),
      F.IsSliding ι₀ id (Γ z₀) z₀ U Γ (fun z ↦ Γ z 1) ∧
        EqOn (Γ z₀) γ (Icc 0 (min (s₀ + j * d) (1 - d))) := by
    induction j with
    | zero =>
      obtain ⟨U, Γ, hsl, heq⟩ := hR₀
      exact ⟨U, Γ, hsl, heq.mono (Icc_subset_Icc le_rfl (by simp))⟩
    | succ j ih =>
      obtain ⟨U, Γ, hsl, heq⟩ := ih
      set σ := min (s₀ + j * d) (1 - d)
      set σ' := min (s₀ + (j + 1 : ℕ) * d) (1 - d)
      have hσ₀ : 0 < σ := lt_min (by positivity) (by linarith)
      have hσ₁ : σ ≤ 1 - d := min_le_right _ _
      have hσ'₁ : σ' ≤ 1 - d := min_le_right _ _
      have hσσ' : σ ≤ σ' := min_le_min_right _ (by push_cast; linarith)
      have hσ'σ : σ' ≤ σ + d := by
        rw [← min_add_add_right]
        exact min_le_min (by push_cast; linarith) (by linarith)
      have hmin : min σ d ≤ d := min_le_right _ _
      have hmin' : min σ d ≤ σ := min_le_left _ _
      have hmin₀ : 0 < min σ d := lt_min hσ₀ hd
      obtain ⟨φ, hφ, hi⟩ := hchart σ ⟨hσ₀.le, by linarith⟩
      have hsrc : MapsTo γ (Icc (σ - min σ d / 2) (σ' + d)) φ.source := by
        intro u hu
        have h₁ := hu.1
        have h₂ := hu.2
        exact hi u ⟨by linarith, by linarith⟩ (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
      exact exists_isSliding_id_extend hφ le_rfl hγ (by linarith) (by linarith) hσσ' hd
        (by linarith) hsrc hsl heq
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / d)
  have hjd : 1 < j * d := (div_lt_iff₀ hd).1 hj
  obtain ⟨U, Γ, hsl, heq⟩ := hiter j
  exact ⟨U, Γ, hsl, heq.mono (Icc_subset_Icc le_rfl (le_min (by linarith) (by linarith)))⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace HN N₁] {ι₁ : N₁ → M} {z₁ : N₁}

/-- **The last step along `γ`.** If the paths of a family follow `γ` up to the time `b`, and `γ`
stays on `[a, 1]`, `a < b`, in a foliation chart adapted to a transversal `ι₁` on which `γ` ends,
then blending onto `γ` in this chart gives a sliding of `γ` to `ι₁`: in an adapted chart the
plaque of each path meets `ι₁` where the horizontal coordinate of `γ 1` vanishes. -/
private theorem exists_isSliding_of_isAdaptedChart
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} {σ : PartialDiffeomorph J 𝓘(ℝ, Q) N₁ Q m}
    (hφ : F.IsAdaptedChart ι₁ φ σ) (hm : 1 ≤ m) (hγ : F.IsLeafwisePath γ) (hγ₁ : γ 1 = ι₁ z₁)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hγφ : MapsTo γ (Icc a 1) φ.source)
    {U : Set N₀} {Γ : N₀ → ℝ → M} (hsl : F.IsSliding ι₀ id (Γ z₀) z₀ U Γ fun z ↦ Γ z 1)
    (heq : EqOn (Γ z₀) γ (Icc 0 b)) :
    ∃ (U : Set N₀) (Γ : N₀ → ℝ → M) (h : N₀ → N₁), F.IsSliding ι₀ ι₁ γ z₀ U Γ h := by
  have hw (u : ℝ) (hu : u ∈ Icc a 1) : (φ (γ u)).2 = (φ (γ a)).2 :=
    (hφ.snd_eq_of_isLeafwisePath (zero_lt_one.trans_le hm).ne' hγ (Icc_subset_Icc ha hu.2)
      (hγφ.mono_left (Icc_subset_Icc le_rfl hu.2)) hu.1).symm
  have hΓa : Γ z₀ a = γ a := heq ⟨ha, hab.le⟩
  obtain ⟨V, hVU, hVs, hsl'⟩ := exists_isSliding_id_blendPath hφ.toIsFoliationChart hm hsl ha hab
    hb (fun t ht ↦ by
      rw [heq ⟨ha.trans ht.1, ht.2⟩]
      exact hγφ ⟨ht.1, ht.2.trans hb⟩)
    (x := fun t ↦ (φ (γ t)).1)
    (fun t ht ↦ contDiffWithinAt_fst_comp hm (hγ.contMDiffOn t ⟨ha.trans ht.1.le, ht.2⟩)
      (hγφ ⟨ht.1.le, ht.2⟩))
    (fun t ht ↦ by
      rw [hΓa, ← hw t ht]
      exact φ.map_source (hγφ ht))
  -- The paths end on the plaques at the transverse coordinates `w z`, which meet `ι₁`.
  set w : N₀ → Q := fun z ↦ (φ (Γ z a)).2
  have hwc : ContinuousOn w V := fun z hz ↦
    have hmaps : MapsTo (fun z : N₀ ↦ (z, a)) V (U ×ˢ Icc 0 1) :=
      fun z hz ↦ ⟨hVU hz, ha, hab.le.trans hb⟩
    (ContinuousAt.comp_continuousWithinAt (x := z) (φ.continuousAt (hVs z hz ⟨le_rfl, hab.le⟩))
      ((hsl.continuousOn_uncurry (z, a) (hmaps hz)).comp_of_eq
        (continuousWithinAt_id.prodMk continuousWithinAt_const) hmaps rfl)).snd
  have hσz₁ : z₁ ∈ σ.source := hφ.mem_source_iff.2 (hγ₁ ▸ hγφ ⟨hab.le.trans hb, le_rfl⟩)
  have hw₀ : w z₀ ∈ σ.target := by
    simp only [w]
    rw [hΓa, ← hw 1 ⟨hab.le.trans hb, le_rfl⟩, hγ₁, hφ.snd_apply hσz₁]
    exact σ.map_source hσz₁
  have hx₁ : (φ (γ 1)).1 = 0 := by rw [hγ₁, hφ.apply_eq z₁ hσz₁]
  refine ⟨V ∩ w ⁻¹' σ.target, _, fun z ↦ σ.symm (w z),
    { isOpen := hwc.isOpen_inter_preimage hsl'.isOpen σ.open_target
      mem := ⟨hsl'.mem, hw₀⟩
      continuousOn_uncurry := hsl'.continuousOn_uncurry.mono (prod_mono inter_subset_left le_rfl)
      isLeafwisePath := fun z hz ↦ hsl'.isLeafwisePath z hz.1
      apply_zero := fun z hz ↦ hsl'.apply_zero z hz.1
      apply_one := fun z hz ↦ ?_
      eqOn := fun t ht ↦ ?_ }⟩
  · -- In the adapted chart, the plaque at `w z` meets `ι₁` at `ι₁ (σ.symm (w z))`.
    rw [blendPath_of_lt_of_le hab (by linarith) (by linarith), hx₁, ← hφ.apply_symm_eq hz.2]
    exact φ.left_inv (hφ.mem_source_iff.1 (σ.map_target hz.2))
  · rcases le_or_gt t a with h | h
    · rw [blendPath_of_le h]
      exact heq ⟨ht.1, h.trans hab.le⟩
    rw [blendPath_eq_symm hab (hVs z₀ hsl'.mem)
      (fun u hu ↦ by rw [heq ⟨ha.trans hu.1, hu.2⟩]) h.le, hΓa, ← hw t ⟨h.le, ht.2⟩,
      Prod.mk.eta]
    exact φ.left_inv (hγφ ⟨h.le, ht.2⟩)

/-- **Existence of slidings.** On a manifold modelled on a finite-dimensional real space without
boundary, let `γ` be a leafwise path of a foliation of class at least one, running from a point
`ι₀ z₀` of a map `ι₀` continuous near `z₀` to an interior point `ι₁ z₁` of a transversal `ι₁`.
Then `γ` slides from `ι₀` to `ι₁`: there is a family `Γ` of leafwise paths over an open
neighbourhood `U` of `z₀`, jointly continuous, with `Γ z₀ = γ` on `[0, 1]`, running from `ι₀ z` to
`ι₁ (h z)`. The endpoint germ of such a sliding is the holonomy germ of `γ`
(`TauCeti.Foliation.IsSliding.germ_eq_of_isSliding`). -/
theorem exists_isSliding [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold J 1 N₁]
    (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ) (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z)
    (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J 1 ι₁) (hγ₁ : γ 1 = ι₁ z₁)
    (hz₁ : J.IsInteriorPoint z₁) :
    ∃ (U : Set N₀) (Γ : N₀ → ℝ → M) (h : N₀ → N₁), F.IsSliding ι₀ ι₁ γ z₀ U Γ h := by
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective
    (mfderiv J I ι₁ z₁).toLinearMap (hι₁.mfderiv_injective one_ne_zero z₁)
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  have hP : finrank ℝ (Fin k → ℝ) = k := finrank_fin_fun ℝ
  have hPQ : finrank ℝ (Fin k → ℝ) + finrank ℝ G = finrank ℝ E := by
    rw [hP, add_comm]
    exact hι₁.finrank_add_eq one_ne_zero z₁
  -- A chart `φ` adapted to `ι₁` at `ι₁ z₁`, containing `γ` on `[1 - 2e/3, 1]`.
  obtain ⟨φ, σ, -, hφ, hz₁φ, -, -⟩ := hι₁.exists_isAdaptedChart (P := Fin k → ℝ) (m := 1) le_rfl
    (by simpa using hn) hP hPQ hz₁
  obtain ⟨η, hη, hηφ⟩ := Metric.mem_nhdsWithin_iff.1
    (hγ.continuousOn 1 (right_mem_Icc.2 zero_le_one) (φ.open_source.mem_nhds (hγ₁ ▸ hz₁φ)))
  set e := min η 1
  have he : 0 < e := lt_min hη one_pos
  have heη : e ≤ η := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  have hγφ : MapsTo γ (Icc (1 - 2 * e / 3) 1) φ.source := fun u hu ↦ hηφ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hu.1, hu.2], by linarith [hu.1], hu.2⟩
  -- A family following `γ` up to the time `1 - e / 3`, finished in `φ`.
  obtain ⟨U, Γ, hsl, heq⟩ := exists_isSliding_id_of_lt_one hn hP hPQ hγ h₀ hγ₀
    (s := 1 - e / 3) (by linarith)
  exact exists_isSliding_of_isAdaptedChart hφ le_rfl hγ hγ₁ (by linarith) (by linarith)
    (by linarith) hγφ hsl heq

/-- **Holonomy germs are germs of diffeomorphisms.** On a Hausdorff σ-compact manifold modelled on
a finite-dimensional real space without boundary, a leafwise path of a foliation of class at least
one between two boundaryless transversals `ι₀` and `ι₁` has a sliding from `ι₀` to `ι₁` whose
endpoint map is a local diffeomorphism on its parameter set. -/
theorem exists_isSliding_isLocalDiffeomorphOn [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
    {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ G₀ H₀} [ChartedSpace H₀ N₀]
    [IsManifold J₀ 1 N₀] [BoundarylessManifold J₀ N₀] [IsManifold J 1 N₁]
    [BoundarylessManifold J N₁] (hn : 1 ≤ n) (hγ : F.IsLeafwisePath γ)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hγ₀ : γ 0 = ι₀ z₀) (hι₁ : F.IsTransversal J 1 ι₁)
    (hγ₁ : γ 1 = ι₁ z₁) :
    ∃ (U : Set N₀) (Γ : N₀ → ℝ → M) (h : N₀ → N₁),
      F.IsSliding ι₀ ι₁ γ z₀ U Γ h ∧ IsLocalDiffeomorphOn J₀ J 1 h U := by
  obtain ⟨U, Γ, h, hs⟩ := exists_isSliding hn hγ
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hγ₀ hι₁ hγ₁
    BoundarylessManifold.isInteriorPoint
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective
    (mfderiv J I ι₁ z₁).toLinearMap (hι₁.mfderiv_injective one_ne_zero z₁)
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  have : FiniteDimensional ℝ G₀ := FiniteDimensional.of_injective
    (mfderiv J₀ I ι₀ z₀).toLinearMap (hι₀.mfderiv_injective one_ne_zero z₀)
  have : CompleteSpace G₀ := FiniteDimensional.completeSpace ℝ G₀
  have hP : finrank ℝ (Fin k → ℝ) = k := finrank_fin_fun ℝ
  have hPQ : finrank ℝ (Fin k → ℝ) + finrank ℝ G = finrank ℝ E := by
    rw [hP, add_comm]
    exact hι₁.finrank_add_eq one_ne_zero z₁
  obtain ⟨α, -, φ, hc, -⟩ := exists_isGoodFoliationCover F (P := Fin k → ℝ) (Q := G) (m := 1)
    le_rfl (by simpa using hn) hP hPQ
  exact ⟨U, Γ, h, hs, hc.isLocalDiffeomorphOn_of_isSliding le_rfl hs hι₀ hι₁⟩

end TauCeti.Foliation
