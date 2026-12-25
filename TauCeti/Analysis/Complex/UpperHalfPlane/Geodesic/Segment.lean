/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle.Between
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geodesic segments and the convexity of half-planes

`UpperHalfPlane.geodesicSegment z w` is the geodesic segment from `z` to `w`: the image of
`[0, dist z w]` under the geodesic line `geodesicBetween z w`. The point-keyed API lives in the
`UpperHalfPlane` namespace (`UpperHalfPlane.mem_geodesicSegment_iff`,
`UpperHalfPlane.geodesicSegment_comm`, `UpperHalfPlane.isCompact_geodesicSegment`, …), and
segments transform naturally under `PSL(2, ℝ)` (`smul_geodesicSegment`).

If an endpoint minimizes distance to a point along the segment, the other endpoint is at least
as close to that endpoint as to the given point
(`dist_le_dist_of_forall_mem_geodesicSegment`).

Along any geodesic line the real part is monotone or antitone
(`monotone_re_geodesicLine_or_antitone`), and a segment of a semicircle between two real points
consists of the points of the line whose real part lies between those of its ends
(`geodesicSegment_eq_setOf_re_mem_uIcc`); the set of parameters at which a geodesic line lies in
a given half-plane or its closure is an interval
(`ordConnected_preimage_geodesicLine_rightHalfPlane` and companions); and half-planes and
their closures are convex: they contain the segment between any two of their points
(`geodesicSegment_subset_rightHalfPlane`, …, `geodesicSegment_subset_closure_leftHalfPlane`).
Convexity is what makes the triangles and polygons bounded by such half-planes convex.
An interior point of an interval in a closed half-plane lies in the open half-plane unless the
supporting lines coincide (`geodesicLine_mem_leftHalfPlane_of_mem_closure`). Hence crossing a
line on the segment from a point strictly inside a family of half-planes to a point violating
only one of them gives a point of that line strictly inside the others
(`exists_geodesicLine_mem_leftHalfPlane_of_notMem`).

Source: Walkden, *Hyperbolic geometry* (MATH32051 lecture notes, Manchester 2019), §7.1 (the
segment `[z, w]`) and Solution 14.1 (half-planes are convex); Katok, *Fuchsian groups,
geodesic flows…*, Clay Math. Proc. 10 (2010), Theorem 3.1 p. 10 (geodesics are semicircles and
vertical rays).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Set UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

/-! ### Segments -/

/-- The geodesic segment from `z` to `w`. -/
def geodesicSegment (z w : ℍ) : Set ℍ :=
  geodesicLine (geodesicBetween z w) '' Icc 0 (dist z w)

-- The body of `geodesicSegment` is not `@[expose]`d, so downstream modules rewrite with this.
/-- The geodesic segment from `z` to `w`, unfolded: the image of `[0, dist z w]` under the geodesic
line from `z` to `w`. -/
theorem geodesicSegment_def (z w : ℍ) :
    geodesicSegment z w = geodesicLine (geodesicBetween z w) '' Icc 0 (dist z w) := by
  rfl

/-- Membership in `geodesicSegment z w`. -/
theorem mem_geodesicSegment_iff (z w u : ℍ) :
    u ∈ geodesicSegment z w ↔ ∃ t ∈ Icc 0 (dist z w), geodesicLine (geodesicBetween z w) t = u :=
  Iff.rfl

/-- `z` lies on the segment from `z` to `w`. -/
@[simp]
theorem left_mem_geodesicSegment (z w : ℍ) : z ∈ geodesicSegment z w :=
  ⟨0, ⟨le_rfl, dist_nonneg⟩, geodesicLine_geodesicBetween_zero z w⟩

/-- `w` lies on the segment from `z` to `w`. -/
@[simp]
theorem right_mem_geodesicSegment (z w : ℍ) : w ∈ geodesicSegment z w :=
  ⟨dist z w, ⟨dist_nonneg, le_rfl⟩, geodesicLine_geodesicBetween_dist z w⟩

/-- The segment from a point to itself is that point. -/
@[simp]
theorem geodesicSegment_self (z : ℍ) : geodesicSegment z z = {z} := by
  rw [geodesicSegment, dist_self, Icc_self, image_singleton, geodesicLine_geodesicBetween_zero]

/-- A segment lies on the geodesic line through its endpoints. -/
theorem geodesicSegment_subset_range_geodesicLine (z w : ℍ) :
    geodesicSegment z w ⊆ Set.range (geodesicLine (geodesicBetween z w)) :=
  image_subset_range _ _

/-- The segment does not depend on the order of its endpoints. -/
theorem geodesicSegment_comm (z w : ℍ) : geodesicSegment w z = geodesicSegment z w := by
  rcases eq_or_ne z w with rfl | hzw
  · rfl
  have key : ∀ t, geodesicLine (geodesicBetween w z) t =
      geodesicLine (geodesicBetween z w) (dist z w - t) := fun t ↦ by
    rw [geodesicBetween_swap hzw, geodesicLine_mul_pslS, geodesicLine_mul_dilation, sub_eq_add_neg]
  rw [geodesicSegment, geodesicSegment, dist_comm w z, funext key,
    ← image_image (geodesicLine (geodesicBetween z w)) (fun t ↦ dist z w - t),
    ← uIcc_of_le dist_nonneg, image_const_sub_uIcc, sub_zero, sub_self, uIcc_of_ge dist_nonneg,
    uIcc_of_le dist_nonneg]

/-- Segments are compact. -/
theorem isCompact_geodesicSegment (z w : ℍ) : IsCompact (geodesicSegment z w) :=
  isCompact_Icc.image (isometry_geodesicLine _).continuous

/-- Segments are closed. -/
theorem isClosed_geodesicSegment (z w : ℍ) : IsClosed (geodesicSegment z w) :=
  (isCompact_geodesicSegment z w).isClosed

/-- Segments are path-connected. -/
theorem isPathConnected_geodesicSegment (z w : ℍ) : IsPathConnected (geodesicSegment z w) :=
  ((convex_Icc 0 (dist z w)).isPathConnected (nonempty_Icc.2 dist_nonneg)).image
    (isometry_geodesicLine _).continuous

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- The segment between two points of a unit-speed geodesic is the image of the interval
between their parameters. The parameters may be given in either order. -/
@[simp]
theorem geodesicSegment_geodesicLine {g : PSL(2, ℝ)} {s t : ℝ} :
    geodesicSegment (geodesicLine g s) (geodesicLine g t) = geodesicLine g '' uIcc s t := by
  wlog hst : s ≤ t generalizing s t
  · rw [← geodesicSegment_comm, uIcc_comm]
    exact this (s := t) (t := s) (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hst
  · simp
  rw [geodesicSegment_def, geodesicBetween_geodesicLine_of_lt g hst,
    dist_geodesicLine, abs_sub_comm, abs_of_pos (sub_pos.mpr hst), uIcc_of_le hst.le]
  have h : geodesicLine (g * ↑(Matrix.SpecialLinearGroup.dilation s)) =
      geodesicLine g ∘ (fun u ↦ s + u) :=
    funext (geodesicLine_mul_dilation g s)
  rw [h, image_comp, image_const_add_Icc, add_zero, add_sub_cancel]

/-- **Segments of a semicircular geodesic are real-part intervals.** For two points `z`, `w` of
the geodesic line running from the real point `e₀` to the real point `e₁ > e₀`, the geodesic
segment from `z` to `w` consists of the points of the line whose real part lies between `Re z`
and `Re w`. -/
theorem geodesicSegment_eq_setOf_re_mem_uIcc {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) (h : e₀ < e₁)
    {z w : ℍ} (hz : z ∈ range (geodesicLine g)) (hw : w ∈ range (geodesicLine g)) :
    geodesicSegment z w = {u | u ∈ range (geodesicLine g) ∧ u.re ∈ uIcc z.re w.re} := by
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨t, rfl⟩ := hw
  -- along the line, the real part is a strictly monotone function of the parameter
  have key (r : ℝ) := Set.ext_iff.1
    ((OrderEmbedding.ofStrictMono _ (strictMono_re_geodesicLine h₀ h₁ h)).preimage_uIcc s t) r
  rw [geodesicSegment_geodesicLine]
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, rfl⟩, (key r).2 hr⟩
  · rintro ⟨⟨r, rfl⟩, hr⟩
    exact ⟨r, (key r).1 hr, rfl⟩

/-- Segments transform naturally under the action. -/
@[simp]
theorem smul_geodesicSegment (h : PSL(2, ℝ)) (z w : ℍ) :
    h • geodesicSegment z w = geodesicSegment (h • z) (h • w) := by
  rcases eq_or_ne z w with rfl | hzw
  · rw [geodesicSegment_self, geodesicSegment_self, smul_set_singleton]
  rw [geodesicSegment, geodesicSegment, geodesicBetween_smul h hzw, (isometry_smul ℍ h).dist_eq,
    ← image_smul, image_image]
  simp only [smul_geodesicLine]

/-! ### Distance comparison at a segment minimizer -/

private theorem cosh_dist_geodesicLine_one (w : ℍ) (t : ℝ) :
    Real.cosh (dist w (geodesicLine 1 t)) =
      (w.re ^ 2 + w.im ^ 2 + Real.exp t ^ 2) / (2 * w.im * Real.exp t) := by
  rw [cosh_dist', geodesicLine_one_apply]
  simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_zero]

private theorem normSq_le_one_of_dist_geodesicLine_min {w : ℍ} {d : ℝ} (hd : 0 < d)
    (h : ∀ t ∈ Icc 0 d, dist w (geodesicLine 1 0) ≤ dist w (geodesicLine 1 t)) :
    w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  by_contra! hn
  -- At any height strictly between 1 and the squared norm, the distance decreases.
  let a := min (Real.exp d) ((w.re ^ 2 + w.im ^ 2 + 1) / 2)
  have ha : 1 < a := lt_min (Real.one_lt_exp_iff.2 hd) (by linarith)
  have ha' : 0 < a := zero_lt_one.trans ha
  have haNorm : a < w.re ^ 2 + w.im ^ 2 := (min_le_right _ _).trans_lt (by linarith)
  have ht : Real.log a ∈ Icc 0 d := ⟨Real.log_nonneg ha.le,
    (Real.log_le_iff_le_exp ha').2 (min_le_left _ _)⟩
  have hle : Real.cosh (dist w (geodesicLine 1 0)) ≤
      Real.cosh (dist w (geodesicLine 1 (Real.log a))) := by
    simpa only [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg] using h (Real.log a) ht
  rw [cosh_dist_geodesicLine_one, cosh_dist_geodesicLine_one, Real.exp_zero, Real.exp_log ha',
    one_pow, mul_one, div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have hneg : (2 * w.im) * ((a - 1) * (a - (w.re ^ 2 + w.im ^ 2))) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (sub_pos.2 ha) (sub_neg.2 haNorm))
  nlinarith only [hle, hneg]

private theorem dist_geodesicLine_one_le_dist_of_normSq_le_one {w : ℍ} {d : ℝ}
    (hd : 0 ≤ d) (h : w.re ^ 2 + w.im ^ 2 ≤ 1) :
    dist (geodesicLine 1 0) (geodesicLine 1 d) ≤ dist w (geodesicLine 1 d) := by
  have him : w.im ≤ 1 := by
    nlinarith only [w.im_pos, h, sq_nonneg w.re]
  have he := Real.one_le_exp_iff.2 hd
  rw [← abs_of_nonneg (dist_nonneg (x := geodesicLine 1 0) (y := geodesicLine 1 d)),
    ← abs_of_nonneg (dist_nonneg (x := w) (y := geodesicLine 1 d)), ← Real.cosh_le_cosh]
  rw [cosh_dist_geodesicLine_one, cosh_dist_geodesicLine_one,
    geodesicLine_one_apply (t := 0)]
  simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, Real.exp_zero,
    zero_pow (by decide : 2 ≠ 0), one_pow, zero_add, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- The distance comparison at height 1 is nonnegative, and only increases with height.
  have hnonneg : 0 ≤ (2 * Real.exp d) *
      (w.re ^ 2 + (w.im - 1) ^ 2 + (1 - w.im) * (Real.exp d ^ 2 - 1)) := by
    exact mul_nonneg (by positivity) (add_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.2 him) (by nlinarith only [he, sq_nonneg (Real.exp d - 1)])))
  nlinarith only [hnonneg]

/-- If the initial point of a geodesic segment minimizes distance to a point along the
segment, then the other endpoint is at least as close to the initial point as to the given point. -/
theorem dist_le_dist_of_forall_mem_geodesicSegment {x p q : ℍ}
    (h : ∀ z ∈ geodesicSegment p q, dist x p ≤ dist x z) : dist q p ≤ dist q x := by
  by_cases hpq : p = q
  · simp [← hpq]
  let g := geodesicBetween p q
  let w : ℍ := g⁻¹ • x
  have hg (t : ℝ) : g⁻¹ • geodesicLine g t = geodesicLine 1 t := by
    rw [smul_geodesicLine, inv_mul_cancel]
  have h0 : g⁻¹ • p = geodesicLine 1 0 := by
    rw [← hg, geodesicLine_geodesicBetween_zero]
  have hd : g⁻¹ • q = geodesicLine 1 (dist p q) := by
    rw [← hg, geodesicLine_geodesicBetween_dist]
  have hmin (t : ℝ) (ht : t ∈ Icc 0 (dist p q)) :
      dist w (geodesicLine 1 0) ≤ dist w (geodesicLine 1 t) := by
    rw [← h0, ← hg]
    simpa only [w, dist_smul] using h _ ((mem_geodesicSegment_iff _ _ _).2 ⟨t, ht, rfl⟩)
  rw [dist_comm q p, dist_comm q x, ← dist_smul g⁻¹ p q, ← dist_smul g⁻¹ x q, h0, hd]
  exact dist_geodesicLine_one_le_dist_of_normSq_le_one dist_nonneg
    (normSq_le_one_of_dist_geodesicLine_min (dist_pos.2 hpq) hmin)

/-! ### The real part is monotone along a geodesic line -/

/-- The real part of `geodesicLine ↑A t`, in the entries of a representative `A ∈ SL(2, ℝ)`. -/
private theorem re_geodesicLine_mk (A : SL(2, ℝ)) (t : ℝ) :
    (geodesicLine (↑A : PSL(2, ℝ)) t).re =
      (A 0 0 * A 1 0 * Real.exp t ^ 2 + A 0 1 * A 1 1) /
        (A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2) := by
  rw [geodesicLine_def, UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  rw [Complex.div_re, ← add_div]
  congr 1 <;>
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

/-- Along a geodesic line the real part is monotone or antitone: the line is a vertical ray or a
semicircle centred on the real axis, traversed once.
Source: Katok, *Fuchsian groups, geodesic flows…* (Clay Math. Proc. 10), Theorem 3.1 p. 10. -/
theorem monotone_re_geodesicLine_or_antitone (g : PSL(2, ℝ)) :
    Monotone (fun t ↦ (geodesicLine g t).re) ∨ Antitone (fun t ↦ (geodesicLine g t).re) := by
  induction g using QuotientGroup.induction_on with
  | _ A =>
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  -- the denominator `c² s + d²` is positive, as `(c, d) ≠ (0, 0)`
  have hden₀ (s : ℝ) : 0 < A 1 0 ^ 2 * Real.exp s ^ 2 + A 1 1 ^ 2 := by
    rcases eq_or_ne (A 1 1) 0 with hd | hd
    · have hc : A 1 0 ≠ 0 := by rintro hc; rw [hc, hd] at hdet; simp at hdet
      positivity
    · positivity
  have key (s t : ℝ) : (geodesicLine (↑A : PSL(2, ℝ)) t).re - (geodesicLine (↑A : PSL(2, ℝ)) s).re =
      A 1 0 * A 1 1 * (Real.exp t ^ 2 - Real.exp s ^ 2) /
        ((A 1 0 ^ 2 * Real.exp s ^ 2 + A 1 1 ^ 2) * (A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2)) := by
    have h₁ := (hden₀ s).ne'
    have h₂ := (hden₀ t).ne'
    rw [re_geodesicLine_mk, re_geodesicLine_mk]
    field_simp
    linear_combination (A 1 0 * A 1 1 * (Real.exp t ^ 2 - Real.exp s ^ 2)) * hdet
  have hexp {s t : ℝ} (hst : s ≤ t) : 0 ≤ Real.exp t ^ 2 - Real.exp s ^ 2 :=
    sub_nonneg.2 (pow_le_pow_left₀ (Real.exp_pos s).le (Real.exp_le_exp.2 hst) 2)
  have hden (s t : ℝ) := (mul_pos (hden₀ s) (hden₀ t)).le
  rcases le_or_gt 0 (A 1 0 * A 1 1) with hcd | hcd
  · refine Or.inl fun s t hst ↦ sub_nonneg.1 ?_
    rw [key s t]
    exact div_nonneg (mul_nonneg hcd (hexp hst)) (hden s t)
  · refine Or.inr fun s t hst ↦ sub_nonpos.1 ?_
    rw [key s t]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcd.le (hexp hst))
      (hden s t)

/-- The preimage of an interval under the real part along a geodesic line is an interval. -/
private theorem ordConnected_preimage_re_geodesicLine (g : PSL(2, ℝ)) {S : Set ℝ}
    (hS : S.OrdConnected) : ((fun t ↦ (geodesicLine g t).re) ⁻¹' S).OrdConnected :=
  (monotone_re_geodesicLine_or_antitone g).elim hS.preimage_mono hS.preimage_anti

/-- The parameters at which a geodesic line lies in an open right half-plane form an interval. -/
theorem ordConnected_preimage_geodesicLine_rightHalfPlane (g k : PSL(2, ℝ)) :
    (geodesicLine g ⁻¹' rightHalfPlane k).OrdConnected := by
  simpa only [preimage, mem_rightHalfPlane_iff, smul_geodesicLine, mem_Ioi] using
    ordConnected_preimage_re_geodesicLine (k⁻¹ * g) ordConnected_Ioi

/-- The parameters at which a geodesic line lies in the closure of a right half-plane form an
interval. -/
theorem ordConnected_preimage_geodesicLine_closure_rightHalfPlane (g k : PSL(2, ℝ)) :
    (geodesicLine g ⁻¹' closure (rightHalfPlane k)).OrdConnected := by
  simpa only [preimage, mem_closure_rightHalfPlane_iff, smul_geodesicLine, mem_Ici] using
    ordConnected_preimage_re_geodesicLine (k⁻¹ * g) ordConnected_Ici

/-- The parameters at which a geodesic line lies in an open left half-plane form an interval. -/
theorem ordConnected_preimage_geodesicLine_leftHalfPlane (g k : PSL(2, ℝ)) :
    (geodesicLine g ⁻¹' leftHalfPlane k).OrdConnected := by
  simpa only [preimage, mem_leftHalfPlane_iff, smul_geodesicLine, mem_Iio] using
    ordConnected_preimage_re_geodesicLine (k⁻¹ * g) ordConnected_Iio

/-- The parameters at which a geodesic line lies in the closure of a left half-plane form an
interval. -/
theorem ordConnected_preimage_geodesicLine_closure_leftHalfPlane (g k : PSL(2, ℝ)) :
    (geodesicLine g ⁻¹' closure (leftHalfPlane k)).OrdConnected := by
  simpa only [preimage, mem_closure_leftHalfPlane_iff, smul_geodesicLine, mem_Iic] using
    ordConnected_preimage_re_geodesicLine (k⁻¹ * g) ordConnected_Iic

/-- An interior point of a geodesic interval in a closed half-plane is strictly in that
half-plane unless the two supporting geodesic lines coincide. -/
theorem geodesicLine_mem_leftHalfPlane_of_mem_closure {g k : PSL(2, ℝ)} {s u t : ℝ}
    (hsu : s < u) (hut : u < t)
    (hs : geodesicLine g s ∈ closure (leftHalfPlane k))
    (ht : geodesicLine g t ∈ closure (leftHalfPlane k))
    (hne : Set.range (geodesicLine g) ≠ Set.range (geodesicLine k)) :
    geodesicLine g u ∈ leftHalfPlane k := by
  have hu : geodesicLine g u ∈ closure (leftHalfPlane k) :=
    (ordConnected_preimage_geodesicLine_closure_leftHalfPlane g k).out hs ht ⟨hsu.le, hut.le⟩
  rw [mem_closure_leftHalfPlane_iff] at hs ht hu
  rw [mem_leftHalfPlane_iff]
  by_contra h
  have hu0 := le_antisymm hu (le_of_not_gt h)
  -- A second common point would identify the supporting lines. Monotonicity forces such
  -- a point if the interior parameter lies on the boundary.
  have unique {v : ℝ} (hvu : v ≠ u) (hv : (k⁻¹ • geodesicLine g v : ℍ).re = 0) : False := by
    have hvk := (mem_range_geodesicLine_iff k _).2 hv
    have huk := (mem_range_geodesicLine_iff k _).2 hu0
    have hpoints := (geodesicLine_injective g).ne hvu
    exact hne (range_geodesicLine_eq_of_mem hpoints ⟨v, rfl⟩ ⟨u, rfl⟩ hvk huk)
  rcases monotone_re_geodesicLine_or_antitone (k⁻¹ * g) with hm | hm
  · have hle := hm hut.le
    simp only [← smul_geodesicLine] at hle
    exact unique hut.ne' (le_antisymm ht (hu0 ▸ hle))
  · have hle := hm hsu.le
    simp only [← smul_geodesicLine] at hle
    exact unique hsu.ne (le_antisymm hs (hu0 ▸ hle))

/-- Crossing the line of `L k` on the segment from a point strictly inside every half-plane of a
family to a point violating only the half-plane of `L k` gives a point of that line strictly
inside the other half-planes of the family. -/
theorem exists_geodesicLine_mem_leftHalfPlane_of_notMem {ι : Type*} {t : Set ι}
    {L : ι → PSL(2, ℝ)} {p x : ℍ} (hp : ∀ j ∈ t, p ∈ leftHalfPlane (L j)) {k : ι} (hk : k ∈ t)
    (hx : ∀ j ∈ t, j ≠ k → x ∈ closure (leftHalfPlane (L j)))
    (hxk : x ∉ closure (leftHalfPlane (L k))) :
    ∃ u : ℝ, ∀ j ∈ t, j ≠ k → geodesicLine (L k) u ∈ leftHalfPlane (L j) := by
  let m := geodesicBetween p x
  let f : ℝ → ℝ := fun τ ↦ (geodesicLine ((L k)⁻¹ * m) τ).re
  have hf : Continuous f := UpperHalfPlane.continuous_re.comp (isometry_geodesicLine _).continuous
  have hf0 : f 0 < 0 := by
    simpa only [f, ← smul_geodesicLine, m, geodesicLine_geodesicBetween_zero,
      mem_leftHalfPlane_iff] using hp k hk
  have hfx : 0 < f (dist p x) := by
    simpa only [f, ← smul_geodesicLine, m, geodesicLine_geodesicBetween_dist,
      mem_closure_leftHalfPlane_iff, not_le] using hxk
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Ioo dist_nonneg hf.continuousOn ⟨hf0, hfx⟩
  obtain ⟨v, hv⟩ : geodesicLine m u ∈ range (geodesicLine (L k)) := by
    rw [mem_range_geodesicLine_iff, smul_geodesicLine]
    exact hfu
  refine ⟨v, fun j hj hjk ↦ hv ▸ geodesicLine_mem_leftHalfPlane_of_mem_closure hu.1 hu.2 ?_ ?_ ?_⟩
  · rw [geodesicLine_geodesicBetween_zero]
    exact subset_closure (hp j hj)
  · rw [geodesicLine_geodesicBetween_dist]
    exact hx j hj hjk
  · intro heq
    exact disjoint_left.1 (disjoint_leftHalfPlane_range_geodesicLine (L j)) (hp j hj)
      (heq ▸ mem_range_geodesicLine_geodesicBetween_left p x)

/-! ### Half-planes are convex -/

/-- A set containing `z` and `w` whose trace on the line from `z` to `w` is an interval of
parameters contains the segment from `z` to `w`. -/
private theorem geodesicSegment_subset_of_ordConnected {S : Set ℍ} {z w : ℍ}
    (h : (geodesicLine (geodesicBetween z w) ⁻¹' S).OrdConnected) (hz : z ∈ S) (hw : w ∈ S) :
    geodesicSegment z w ⊆ S := by
  rintro _ ⟨t, ht, rfl⟩
  refine h.out ?_ ?_ ht
  · simpa only [mem_preimage, geodesicLine_geodesicBetween_zero] using hz
  · simpa only [mem_preimage, geodesicLine_geodesicBetween_dist] using hw

/-- Open right half-planes are convex.
Source: Walkden, *Hyperbolic geometry* (MATH32051), Solution 14.1. -/
theorem geodesicSegment_subset_rightHalfPlane {k : PSL(2, ℝ)} {z w : ℍ}
    (hz : z ∈ rightHalfPlane k) (hw : w ∈ rightHalfPlane k) :
    geodesicSegment z w ⊆ rightHalfPlane k :=
  geodesicSegment_subset_of_ordConnected (ordConnected_preimage_geodesicLine_rightHalfPlane _ k)
    hz hw

/-- Closed right half-planes are convex. -/
theorem geodesicSegment_subset_closure_rightHalfPlane {k : PSL(2, ℝ)} {z w : ℍ}
    (hz : z ∈ closure (rightHalfPlane k)) (hw : w ∈ closure (rightHalfPlane k)) :
    geodesicSegment z w ⊆ closure (rightHalfPlane k) :=
  geodesicSegment_subset_of_ordConnected
    (ordConnected_preimage_geodesicLine_closure_rightHalfPlane _ k) hz hw

/-- Open left half-planes are convex. -/
theorem geodesicSegment_subset_leftHalfPlane {k : PSL(2, ℝ)} {z w : ℍ}
    (hz : z ∈ leftHalfPlane k) (hw : w ∈ leftHalfPlane k) :
    geodesicSegment z w ⊆ leftHalfPlane k :=
  geodesicSegment_subset_of_ordConnected (ordConnected_preimage_geodesicLine_leftHalfPlane _ k)
    hz hw

/-- Closed left half-planes are convex. -/
theorem geodesicSegment_subset_closure_leftHalfPlane {k : PSL(2, ℝ)} {z w : ℍ}
    (hz : z ∈ closure (leftHalfPlane k)) (hw : w ∈ closure (leftHalfPlane k)) :
    geodesicSegment z w ⊆ closure (leftHalfPlane k) :=
  geodesicSegment_subset_of_ordConnected
    (ordConnected_preimage_geodesicLine_closure_leftHalfPlane _ k) hz hw

end TauCeti.UpperHalfPlane
