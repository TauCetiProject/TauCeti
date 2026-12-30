/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.ReProdIm
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Polar
import TauCeti.Topology.Frontier

/-!
# Horizontal strips

Positive real scalings and complex translations map horizontal strips bijectively
onto the strips whose endpoints undergo the corresponding real affine map. These
maps rescale logarithmic strip coordinates to arbitrary boundary heights.

The symmetric strip `TauCeti.symmHorizontalStrip a` defined by `|Im z| < a` is open and convex
(`TauCeti.isOpen_symmHorizontalStrip`, `TauCeti.convex_symmHorizontalStrip`), hence preconnected.
More generally `|r Im z + c| < a` defines a
convex set for all real `r` and `c` (`TauCeti.convex_setOf_abs_mul_im_add_lt`).

On the closed strip `|Im w| ≤ π` the exponential satisfies `|arg (exp w)| = |Im w|`
(`Complex.abs_arg_exp_of_abs_im_le`), so it maps horizontal strips about the real axis onto sectors
without their vertex, and pairs of lines onto pairs of rays (`TauCeti.image_exp_setOf_abs_im`).

A map recovered up to integer multiples of `i`, such as an exponential end lift of a
cylindrical end, is injective on every set whose imaginary parts vary by less than one, such as a
horizontal strip of height one (`TauCeti.Complex.injOn_of_exists_eq_add_intCast_mul_I`).

An open set of the plane whose frontier is, to the right of some `R`, exactly the two horizontal
lines bounding a strip, and which misses a point of the strip to the right of `R`, agrees to the
right of `R` with the complement of the closed strip.

If, as `s → ±∞`, the maps `t ↦ u (s + i t)` on the strip `ℝ × [0, 1]` converge jointly in `s` and
`t ∈ [0, 1]` to limits lying in an open set `U`, as the ends of finite-energy Floer strips converge
to chords, then `u` maps the ends `|ℜ z| ≥ T` into `U` for some `T`
(`TauCeti.exists_forall_mem_of_tendsto_strip_ends`), by compactness of `[0, 1]`. For a map `u`
periodic under `z ↦ z + i`, a cylinder, whose ends converge in this way to loops in a set `V`, this
says that `u z` tends to `V` as `|ℜ z| → ∞`
(`Function.Periodic.tendsto_nhdsSet_of_tendsto_strip_ends`).
-/

public section

namespace Complex

/-- Subtracting a suitable multiple of `τ` puts any point within `Im τ/2` of the real axis. -/
theorem exists_abs_im_sub_intCast_mul_le {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    ∃ j : ℤ, |(t - j * τ).im| ≤ 1 / 2 * τ.im := by
  refine ⟨round (t.im / τ.im), ?_⟩
  have h := abs_sub_round (t.im / τ.im)
  have he : (t - (round (t.im / τ.im) : ℂ) * τ).im =
      τ.im * (t.im / τ.im - round (t.im / τ.im)) := by
    simp only [sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    field_simp
  rw [he, abs_mul, abs_of_pos hτ]
  nlinarith

end Complex

namespace TauCeti

open Complex Set

/-- A positive real scaling followed by a complex translation maps a horizontal strip
bijectively onto the strip with the transformed imaginary endpoints. -/
theorem bijOn_ofReal_mul_add_horizontalStrip {s : ℝ} (hs : 0 < s) (c : ℂ) (l h : ℝ) :
    BijOn (fun w : ℂ => (s : ℂ) * w + c)
      {w : ℂ | w.im ∈ Ioo l h} {w : ℂ | w.im ∈ Ioo (s * l + c.im) (s * h + c.im)} :=
  ((Equiv.mulLeft₀ (s : ℂ) (ofReal_ne_zero.mpr hs.ne')).trans (Equiv.addRight c)).bijOn
    fun w => by simp [hs]

/-- The horizontal strip `|Im z| < a` is open. -/
theorem isOpen_setOf_abs_im_lt (a : ℝ) : IsOpen {z : ℂ | |z.im| < a} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- The open horizontal strip of points at distance less than `c` from the real axis. -/
def symmHorizontalStrip (c : ℝ) : Set ℂ := {t | |t.im| < c}

theorem symmHorizontalStrip_def (c : ℝ) : symmHorizontalStrip c = {t : ℂ | |t.im| < c} := (rfl)

@[simp] theorem mem_symmHorizontalStrip {c : ℝ} {t : ℂ} :
    t ∈ symmHorizontalStrip c ↔ |t.im| < c := (Iff.rfl)

theorem zero_mem_symmHorizontalStrip {c : ℝ} (hc : 0 < c) : (0 : ℂ) ∈ symmHorizontalStrip c := by
  simp [hc]

theorem isOpen_symmHorizontalStrip (c : ℝ) : IsOpen (symmHorizontalStrip c) :=
  isOpen_setOf_abs_im_lt c

/-- The set `|r Im z + c| < a` is convex: a horizontal strip for `r ≠ 0`, and empty or the whole
plane for `r = 0`. -/
theorem convex_setOf_abs_mul_im_add_lt {r c a : ℝ} : Convex ℝ {z : ℂ | |r * z.im + c| < a} := by
  have hS : {z : ℂ | |r * z.im + c| < a} = (r • imLm) ⁻¹' Ioo (-a - c) (a - c) := by
    ext z
    simp [abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
  exact hS ▸ (convex_Ioo _ _).linear_preimage _

/-- The horizontal strip `|Im z| < a` is convex. -/
theorem convex_setOf_abs_im_lt (a : ℝ) : Convex ℝ {z : ℂ | |z.im| < a} := by
  simpa using convex_setOf_abs_mul_im_add_lt (r := 1) (c := 0) (a := a)

/-- The symmetric horizontal strip is convex for every real bound. -/
theorem convex_symmHorizontalStrip (c : ℝ) : Convex ℝ (symmHorizontalStrip c) :=
  convex_setOf_abs_im_lt c

section Exponential

open scoped Real

/-- On the closed strip `|Im w| ≤ π`, the argument of `exp w` has absolute value `|Im w|`. -/
theorem _root_.Complex.abs_arg_exp_of_abs_im_le {w : ℂ} (hw : |w.im| ≤ π) :
    |arg (exp w)| = |w.im| := by
  simpa only [norm_exp_mul_exp_im_mul_I] using
    abs_arg_ofReal_mul_exp_mul_I (norm_pos_iff.2 (exp_ne_zero w)) hw

/-- For a set `t` of real numbers at most `π`, the exponential maps `{w | |Im w| ∈ t}` onto
`{z ≠ 0 | |arg z| ∈ t}`. For `t = [0, b)` and `t = {b}` these are a horizontal strip and its two
boundary lines, mapped onto a sector without its vertex and its two boundary rays. -/
theorem image_exp_setOf_abs_im {t : Set ℝ} (ht : t ⊆ Iic π) :
    exp '' {w | |w.im| ∈ t} = {z | z ≠ 0 ∧ |arg z| ∈ t} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨exp_ne_zero w, by rwa [abs_arg_exp_of_abs_im_le (ht hw)]⟩
  · rintro ⟨hz₀, hz⟩
    exact ⟨log z, by rwa [mem_ofPred_eq, log_im], exp_log hz₀⟩

end Exponential

section StripEnds

open Filter Topology

/-- **The ends of a strip converging into an open set.** Let `u` be a map from the strip
`ℝ × [0, 1]` to a topological space, and suppose that as `s → -∞` and as `s → +∞` the maps
`t ↦ u (s + i t)` converge to `x` and to `y`, jointly in `s` and `t ∈ [0, 1]`, as the ends of a
strip converge to the chords at its ends. If an open set `U` contains `x t` and `y t` for every
`t ∈ [0, 1]`, then `u` maps the two ends `|ℜ z| ≥ T` of the strip into `U`, for some `T`. -/
theorem exists_forall_mem_of_tendsto_strip_ends {X : Type*} [TopologicalSpace X] {u : ℂ → X}
    {x y : ℝ → X} {U : Set X} (hU : IsOpen U) (hx : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ U)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ U)
    (hux : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun p : ℝ × ℝ ↦ u (p.1 + p.2 * I)) (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x t)))
    (huy : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun p : ℝ × ℝ ↦ u (p.1 + p.2 * I)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (y t))) :
    ∃ T, ∀ z : ℂ, T ≤ |z.re| → 0 ≤ z.im → z.im ≤ 1 → u z ∈ U := by
  -- Along either end, near each `t ∈ [0, 1]` the segments `s + i [0, 1]` eventually lie in `U`;
  -- compactness of `[0, 1]` makes this uniform in `t`.
  have hend (l : Filter ℝ) (c : ℝ → X) (hc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U)
      (huc : ∀ t ∈ Icc (0 : ℝ) 1,
        Tendsto (fun p : ℝ × ℝ ↦ u (p.1 + p.2 * I)) (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 (c t))) :
      ∀ᶠ s : ℝ in l, ∀ t ∈ Icc (0 : ℝ) 1, u (s + t * I) ∈ U := by
    have key : {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 → u (p.1 + p.2 * I) ∈ U} ∈
        l ×ˢ 𝓝ˢ (Icc (0 : ℝ) 1) := by
      refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht ↦ ?_
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 ((huc t ht).eventually (hU.mem_nhds (hc t ht)))
      obtain ⟨V, hV, hVB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hB
      exact mem_of_superset (prod_mem_prod hA hV) fun p hp hp₂ ↦ hAB ⟨hp.1, hVB ⟨hp.2, hp₂⟩⟩
    exact (Eventually.curry key).mono fun s hs t ht ↦ hs.self_of_nhdsSet t ht ht
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hend atBot x hx hux)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hend atTop y hy huy)
  refine ⟨max (-a) b, fun z hz hz₀ hz₁ ↦ ?_⟩
  rw [← re_add_im z]
  rcases le_abs'.1 hz with h | h
  · exact ha z.re (by linarith [le_max_left (-a) b]) z.im ⟨hz₀, hz₁⟩
  · exact hb z.re ((le_max_right _ _).trans h) z.im ⟨hz₀, hz₁⟩

/-- **The ends of a cylinder converging to loops in a set.** Let `u` be a map from the plane to a
topological space, periodic under `z ↦ z + i`, and suppose that as `s → -∞` and as `s → +∞` the
loops `t ↦ u (s + i t)` converge to `x` and to `y`, jointly in `s` and `t ∈ [0, 1]`. If the loops
`x` and `y` lie in `V`, then `u z` tends to `V` as `|ℜ z| → ∞`: every neighbourhood of `V` contains
the image of the two ends `|ℜ z| ≥ T` for some `T`. -/
theorem _root_.Function.Periodic.tendsto_nhdsSet_of_tendsto_strip_ends {X : Type*}
    [TopologicalSpace X] {u : ℂ → X} (hper : Function.Periodic u I) {x y : ℝ → X} {V : Set X}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ V) (hy : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ V)
    (hux : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun p : ℝ × ℝ ↦ u (p.1 + p.2 * I)) (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x t)))
    (huy : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun p : ℝ × ℝ ↦ u (p.1 + p.2 * I)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (y t))) :
    Tendsto u (comap (fun z : ℂ ↦ |z.re|) atTop) (𝓝ˢ V) := by
  intro s hs
  obtain ⟨U, hU, hVU, hUs⟩ := mem_nhdsSet_iff_exists.1 hs
  obtain ⟨T, hT⟩ := exists_forall_mem_of_tendsto_strip_ends hU (fun t ht ↦ hVU (hx t ht))
    (fun t ht ↦ hVU (hy t ht)) hux huy
  refine mem_comap.2 ⟨Ici T, Ici_mem_atTop T, fun z hz ↦ hUs ?_⟩
  -- By periodicity, `u` takes the value `u z` at a point of the strip with the same real part.
  obtain ⟨w, hre, him, hw⟩ := hper.exists_re_eq_and_im_mem_Ico_and_apply_eq z
  exact hw ▸ hT w (hre ▸ hz) him.1 him.2.le

end StripEnds

end TauCeti

namespace TauCeti.Complex

open Set

/-- A map `f` on `ℂ` whose composite with some `g` recovers every point of a set `s` up to an
integer multiple of `i` is injective on `s` if the imaginary parts of any two points of `s` differ
by less than one: two points with the same image differ by an integer multiple of `i`. This is the
injectivity of the exponential end lifts of cylindrical ends on horizontal strips of height one,
with `g` a logarithmic end coordinate. -/
theorem injOn_of_exists_eq_add_intCast_mul_I {α : Type*} {f : ℂ → α} {g : α → ℂ} {s : Set ℂ}
    (h : ∀ z ∈ s, ∃ k : ℤ, g (f z) = z + k * Complex.I)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a.im - b.im ∈ Ioo (-1) 1) :
    InjOn f s := by
  intro a ha b hb hab
  obtain ⟨hlo, hhi⟩ := hs a ha b hb
  obtain ⟨k, hk⟩ := h a ha
  obtain ⟨l, hl⟩ := h b hb
  rw [hab, hl] at hk
  -- The real parts agree, and the imaginary parts differ by the integer `l - k`.
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im] at hre him
  have hlt : |((l - k : ℤ) : ℝ)| < 1 := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at hlt
  subst hlt
  exact Complex.ext (by linarith) (by linarith)

end TauCeti.Complex

namespace IsPreconnected

open Complex Set

/-- If, to the right of `R`, the frontier of a set `U ⊆ ℂ` lies on the two horizontal lines at
heights `a` and `b`, then a preconnected set `s` lying to the right of `R` and avoiding both lines
is contained in `U` as soon as it meets `U`. -/
theorem subset_of_forall_mem_frontier_im_eq_or_eq {U s : Set ℂ} {R a b : ℝ}
    (hs : IsPreconnected s) (hfr : ∀ w ∈ frontier U, R < w.re → w.im = a ∨ w.im = b)
    (havoid : ∀ w ∈ s, R < w.re ∧ w.im ≠ a ∧ w.im ≠ b) (hmeet : (s ∩ U).Nonempty) : s ⊆ U :=
  hs.subset_of_disjoint_frontier (Set.disjoint_left.mpr fun w hw hwfr =>
    let h := havoid w hw
    (hfr w hwfr h.1).elim h.2.1 h.2.2) hmeet

end IsPreconnected

namespace IsOpen

open Complex Set

/-- If the frontier of an open set `U ⊆ ℂ` is, to the right of `R`, exactly the two horizontal
lines at heights `lo` and `hi`, and a point `z` of the band between them to the right of `R` is not
in `U`, then every point of `U` to the right of `R` lies strictly below or strictly above the
band. -/
private theorem im_lt_or_lt_im_of_mem_of_mem_frontier_iff_im_eq_or_eq {U : Set ℂ}
    (hUo : IsOpen U) {R hi lo : ℝ}
    (hline : ∀ w : ℂ, R < w.re → (w ∈ frontier U ↔ w.im = hi ∨ w.im = lo)) {z : ℂ}
    (hzR : R < z.re) (hzlo : lo < z.im) (hzhi : z.im < hi) (hz : z ∉ U) {w : ℂ} (hwR : R < w.re)
    (hwU : w ∈ U) : w.im < lo ∨ hi < w.im := by
  have hne : w ∉ frontier U := by
    rw [hUo.frontier_eq]
    exact fun h => h.2 hwU
  rw [hline w hwR, not_or] at hne
  by_contra! hw
  have hS := (convex_halfSpace_re_gt R).inter ((convex_halfSpace_im_gt lo).inter
    (convex_halfSpace_im_lt hi)) |>.isPreconnected.subset_of_forall_mem_frontier_im_eq_or_eq
    (fun v hv hvR => (hline v hvR).mp hv) (fun v hv => ⟨hv.1, hv.2.2.ne, hv.2.1.ne'⟩)
    ⟨w, ⟨hwR, lt_of_le_of_ne hw.1 (Ne.symm hne.2), lt_of_le_of_ne hw.2 hne.1⟩, hwU⟩
  exact hz (hS ⟨hzR, hzlo, hzhi⟩)

/-- If the frontier of an open set `U ⊆ ℂ` is, to the right of `R`, exactly the two horizontal
lines at heights `lo` and `hi`, and a point `z` of the band between them to the right of `R` is
not in `U`, then to the right of `R` the set `U` is exactly the set of points strictly below or
strictly above the band. -/
theorem mem_iff_im_lt_or_lt_im_of_mem_frontier_iff_im_eq_or_eq {U : Set ℂ} (hUo : IsOpen U)
    {R hi lo : ℝ} (hline : ∀ w : ℂ, R < w.re → (w ∈ frontier U ↔ w.im = hi ∨ w.im = lo))
    {z : ℂ} (hzR : R < z.re) (hzlo : lo < z.im) (hzhi : z.im < hi) (hz : z ∉ U) {w : ℂ}
    (hwR : R < w.re) : w ∈ U ↔ w.im < lo ∨ hi < w.im := by
  have hgap : lo < hi := hzlo.trans hzhi
  have hfr (v : ℂ) (hv : v ∈ frontier U) (hvR : R < v.re) : v.im = hi ∨ v.im = lo :=
    (hline v hvR).mp hv
  have hout {w : ℂ} (hwR : R < w.re) (hwU : w ∈ U) : w.im < lo ∨ hi < w.im :=
    im_lt_or_lt_im_of_mem_of_mem_frontier_iff_im_eq_or_eq hUo hline hzR hzlo hzhi hz hwR hwU
  -- Each line lies in the closure of `U`, so `U` meets every open set around a point of it.
  have hcl (h : ℝ) (hh : h = hi ∨ h = lo) : (⟨R + 1, h⟩ : ℂ) ∈ closure U :=
    frontier_subset_closure ((hline _ (lt_add_one R)).mpr hh)
  have habove : {w : ℂ | R < w.re ∧ hi < w.im} ⊆ U := by
    obtain ⟨u, ⟨huR, hulo⟩, huU⟩ := mem_closure_iff.mp (hcl hi (Or.inl rfl)) _
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im))
      ⟨lt_add_one R, hgap⟩
    exact ((convex_halfSpace_re_gt R).inter
      (convex_halfSpace_im_gt hi)).isPreconnected.subset_of_forall_mem_frontier_im_eq_or_eq hfr
      (fun v hv => ⟨hv.1, hv.2.ne', (hgap.trans hv.2).ne'⟩)
      ⟨u, ⟨huR, (hout huR huU).resolve_left hulo.not_gt⟩, huU⟩
  have hbelow : {w : ℂ | R < w.re ∧ w.im < lo} ⊆ U := by
    obtain ⟨u, ⟨huR, huhi⟩, huU⟩ := mem_closure_iff.mp (hcl lo (Or.inr rfl)) _
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im continuous_const))
      ⟨lt_add_one R, hgap⟩
    exact ((convex_halfSpace_re_gt R).inter
      (convex_halfSpace_im_lt lo)).isPreconnected.subset_of_forall_mem_frontier_im_eq_or_eq hfr
      (fun v hv => ⟨hv.1, (hv.2.trans hgap).ne, hv.2.ne⟩)
      ⟨u, ⟨huR, (hout huR huU).resolve_right huhi.not_gt⟩, huU⟩
  exact ⟨hout hwR, fun hw => hw.elim (fun h => hbelow ⟨hwR, h⟩) (fun h => habove ⟨hwR, h⟩)⟩

end IsOpen
