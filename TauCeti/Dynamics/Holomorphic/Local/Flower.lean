/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Dynamics.Holomorphic.Local.Petal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.RootsOfUnity.TwistedRoot
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Dynamics.Holomorphic.Local.TangentToIdentity

/-!
# The Leau–Fatou flower

Let `g z = z + a z ^ (n + 1) + ⋯`, with `n ≥ 1` and `a ≠ 0`, be a holomorphic germ at `0` in `ℂ`
that is tangent to the identity. The Leau–Fatou flower theorem describes its dynamics near `0`:
there are `n` disjoint attracting petals, on which the iterates of `g` converge to `0`, and `n`
disjoint repelling petals, on which those of `g⁻¹` do; attracting and repelling petals alternate
around `0`, and together they fill a punctured neighbourhood of `0`. Petals are the local model of
the parabolic basins of a rational map: they carry the Fatou coordinates and lead to the critical
points in those basins.

Only the expansion `g z - z - a z ^ (n + 1) = o(z ^ (n + 1))` and a strict derivative at `0`, for
the local inverse, are used; every holomorphic germ tangent to the identity, but different from it,
has both.

## Main definitions

* `TauCeti.flowerPetal n c R`: an explicit petal of order `n` around the vector `c`.
* `TauCeti.petalCoord n a`: the coordinate `w = -1 / (n a z ^ n)` in which a germ
  `z + a z ^ (n + 1) + ⋯` is close to the translation by `1`.
* `TauCeti.petalInv n c`: its inverse on the petals around `c`.

## Main results

* `TauCeti.exists_isLeauFatouFlower`: the Leau–Fatou flower theorem, with a sector around the
  attracting or repelling direction in each petal, and with the fact that every orbit converging
  to `0` without reaching it ends up in one attracting petal.
* `TauCeti.eventually_isLeauFatouFlower_flowerPetal`: the same flower with its explicit petals.
* `TauCeti.eventually_isAttractingPetal_flowerPetal`,
  `TauCeti.eventually_isRepellingPetal_flowerPetal`: the petal around a single attracting or
  repelling vector.
* `TauCeti.exists_eventually_iterate_mem_flowerPetal`: orbits converging to `0` enter the petals.
* `TauCeti.bijOn_petalCoord_flowerPetal`: for `n a c ^ n = -1`, the coordinate `TauCeti.petalCoord`
  maps the petal `flowerPetal n c R` bijectively onto the region `R < Re w + |Im w|`, `w ≠ 0`.

No flower contains a periodic orbit other than `{0}`
(`TauCeti.IsLeauFatouFlower.eq_of_isPeriodicPt`), and if `g` is continuous on the closure of an
attracting petal, then its iterates converge uniformly to `0` there
(`TauCeti.IsAttractingPetal.tendstoUniformlyOn_iterate`).

## Proof

If `n a c ^ n = -1`, then in the coordinate `w = (c / z) ^ n = -1 / (n a z ^ n)` the germ is
`w ↦ w + 1 + o(1)` as `w → ∞`. Hence near `0` it increases `Re w + |Im w|` by at least `1 / 2`, and
the region `Re w + |Im w| > R` is mapped into itself when `R` is large. Its preimage under
`z ↦ (c / z) ^ n` has `n` components, one around each `n`-th root `d` of `c ^ n`: the petals
`flowerPetal n d R`. The regions `Re w + |Im w| > R` and `-Re w + |Im w| > R` cover a neighbourhood
of `∞`, and the second one gives in the same way the petals of the inverse germ
`z - a z ^ (n + 1) + ⋯`.

## References

* J. Milnor, *Dynamics in One Complex Variable: Introductory Lectures*, Stony Brook IMS preprint
  1990/5, arXiv:math/9201272, §7: Theorem 7.2, Corollary 7.3 and Lemma 7.6.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Set Topology
open scoped Real

namespace TauCeti

variable {n : ℕ} {c d : ℂ} {R : ℝ}

/-! ### The model petals -/

/-- The petal of order `n` around the vector `c ≠ 0`, with parameter `R > 0`: the image under
`t ↦ c t ^ (1 / n)` of the region `R ‖t‖ ^ 2 < Re t + |Im t|`, a union of two open discs with `0` on
their boundary circles. In terms of `w = 1 / t = (c / z) ^ n` this is the region
`R < Re w + |Im w|`, which contains a right half-plane and is mapped into itself by all maps close
to `w ↦ w + 1`. The petal lies in the sector of opening `3 π / (2 n)` around `c`. -/
def flowerPetal (n : ℕ) (c : ℂ) (R : ℝ) : Set ℂ :=
  (fun t : ℂ => c * t ^ (n⁻¹ : ℂ)) '' {t | R * ‖t‖ ^ 2 < t.re + |t.im|}

/-- The defining formula of `flowerPetal`. -/
theorem mem_flowerPetal {z : ℂ} : z ∈ flowerPetal n c R ↔
    ∃ t : ℂ, R * ‖t‖ ^ 2 < t.re + |t.im| ∧ c * t ^ (n⁻¹ : ℂ) = z := .rfl

/-- The closed version of `flowerPetal`. -/
private def closedPetal (n : ℕ) (c : ℂ) (R : ℝ) : Set ℂ :=
  (fun t : ℂ => c * t ^ (n⁻¹ : ℂ)) '' {t | R * ‖t‖ ^ 2 ≤ t.re + |t.im|}

private lemma inv_re_add_abs_im (t : ℂ) :
    (t⁻¹).re + |(t⁻¹).im| = (t.re + |t.im|) / ‖t‖ ^ 2 := by
  rw [inv_re, inv_im, abs_div, abs_neg, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖t‖), add_div]

private lemma lt_inv_re_add_abs_im_iff {t : ℂ} (ht : t ≠ 0) :
    R < (t⁻¹).re + |(t⁻¹).im| ↔ R * ‖t‖ ^ 2 < t.re + |t.im| := by
  rw [inv_re_add_abs_im, lt_div_iff₀ (by positivity)]

private lemma le_inv_re_add_abs_im_iff {t : ℂ} (ht : t ≠ 0) :
    R ≤ (t⁻¹).re + |(t⁻¹).im| ↔ R * ‖t‖ ^ 2 ≤ t.re + |t.im| := by
  rw [inv_re_add_abs_im, le_div_iff₀ (by positivity)]

private lemma closedPetal_anti (n : ℕ) (c : ℂ) : Antitone (closedPetal n c) := fun _ _ h =>
  image_mono fun _ (ht : _ ≤ _) => (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ht

private lemma re_nonneg_or_im_ne_zero {t : ℂ} (ht : 0 ≤ t.re + |t.im|) : 0 ≤ t.re ∨ t.im ≠ 0 := by
  by_cases h : t.im = 0
  · exact .inl (by simpa [h] using ht)
  · exact .inr h

private lemma mem_slitPlane_of_pos {t : ℂ} (ht : 0 < t.re + |t.im|) : t ∈ slitPlane := by
  by_cases h : t.im = 0
  · exact .inl (by simpa [h] using ht)
  · exact .inr h

private lemma abs_arg_lt_of_pos {t : ℂ} (ht : 0 < t.re + |t.im|) : |arg t| < 3 * π / 4 := by
  by_contra! h
  have hcos : Real.cos (arg t) ≤ -(√2 / 2) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_four, ← Real.cos_pi_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ (abs_arg_le_pi t) (by linarith)
    linarith [Real.pi_pos]
  have hsin : |Real.sin (arg t)| ≤ √2 / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sin_sq_add_cos_sq (arg t), Real.sqrt_nonneg 2]
  rw [← norm_mul_cos_arg t, ← norm_mul_sin_arg t, abs_mul, abs_norm, ← mul_add] at ht
  nlinarith [norm_nonneg t]

private lemma continuousAt_petalMap (n : ℕ) (c : ℂ) {t : ℂ} (ht : 0 ≤ t.re + |t.im|) :
    ContinuousAt (fun t : ℂ => c * t ^ (n⁻¹ : ℂ)) t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuousAt_const
  refine (continuousAt_cpow_const_of_re_pos (re_nonneg_or_im_ne_zero ht) ?_).const_mul c
  rw [← ofReal_natCast, ← ofReal_inv, ofReal_re]
  positivity

private lemma petalMap_zero (hn : n ≠ 0) (c : ℂ) : c * (0 : ℂ) ^ (n⁻¹ : ℂ) = 0 := by
  rw [zero_cpow (by simpa using hn), mul_zero]

private lemma petalMap_pow (hn : n ≠ 0) (c t : ℂ) : (c * t ^ (n⁻¹ : ℂ)) ^ n = c ^ n * t := by
  rw [mul_pow, cpow_nat_inv_pow t hn]

private lemma norm_le_of_mul_sq_le (hR : 0 < R) {t : ℂ} (ht : R * ‖t‖ ^ 2 ≤ t.re + |t.im|) :
    ‖t‖ ≤ 2 / R := by
  rw [le_div_iff₀ hR]
  by_contra! h
  nlinarith [re_le_norm t, Complex.abs_im_le_norm t]

/-- The vertex `0` is not in the petal. -/
theorem zero_notMem_flowerPetal (hc : c ≠ 0) (R : ℝ) : 0 ∉ flowerPetal n c R := by
  rintro ⟨t, ht, h⟩
  have h0 : t = 0 := ((cpow_eq_zero_iff _ _).1 ((mul_eq_zero.1 h).resolve_left hc)).1
  simp [h0] at ht

/-- The petals around a fixed vector shrink as the parameter grows. -/
theorem flowerPetal_anti (n : ℕ) (c : ℂ) : Antitone (flowerPetal n c) := fun _ _ h =>
  image_mono fun _ (ht : _ < _) => (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_lt ht

/-- The petals are open. -/
theorem isOpen_flowerPetal (hn : n ≠ 0) (hc : c ≠ 0) (hR : 0 ≤ R) :
    IsOpen (flowerPetal n c R) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  have hpos : 0 < t.re + |t.im| := lt_of_le_of_lt (by positivity) ht
  have hts := mem_slitPlane_of_pos hpos
  have hd : HasStrictDerivAt (fun t : ℂ => c * t ^ (n⁻¹ : ℂ))
      (c * ((n⁻¹ : ℂ) * t ^ ((n⁻¹ : ℂ) - 1) * 1)) t :=
    ((hasStrictDerivAt_id t).cpow_const (c := (n⁻¹ : ℂ)) hts).const_mul c
  have hne : c * ((n⁻¹ : ℂ) * t ^ ((n⁻¹ : ℂ) - 1) * 1) ≠ 0 := by
    have ht0 : t ≠ 0 := slitPlane_ne_zero hts
    simp [hc, hn, cpow_eq_zero_iff, ht0]
  have ho : IsOpen {t : ℂ | R * ‖t‖ ^ 2 < t.re + |t.im|} := isOpen_lt (by fun_prop) (by fun_prop)
  exact (hd.map_nhds_eq hne).ge (image_mem_map (ho.mem_nhds ht))

private lemma convex_disc (hR : 0 ≤ R) (s : ℝ) :
    Convex ℝ {t : ℂ | R * ‖t‖ ^ 2 < t.re + s * t.im} := by
  have h1 : ConvexOn ℝ univ fun t : ℂ => R • ‖t‖ ^ 2 :=
    ((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2).smul hR
  have h2 : ConcaveOn ℝ univ fun t : ℂ => (reLm + s • imLm) t :=
    (reLm + s • imLm).concaveOn convex_univ
  have h := (h1.sub h2).convex_lt 0
  simpa [sub_neg] using h

private lemma setOf_lt_re_add_abs_im (R : ℝ) : {t : ℂ | R * ‖t‖ ^ 2 < t.re + |t.im|} =
    {t : ℂ | R * ‖t‖ ^ 2 < t.re + 1 * t.im} ∪ {t : ℂ | R * ‖t‖ ^ 2 < t.re + -1 * t.im} := by
  ext t
  simp only [mem_ofPred_eq, mem_union]
  rcases abs_cases t.im with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor <;>
    first | (intro H; first | (left; linarith) | (right; linarith)) | (rintro (H | H) <;> linarith)

/-- The petals are connected. -/
theorem isConnected_flowerPetal (n : ℕ) (c : ℂ) (hR : 0 ≤ R) :
    IsConnected (flowerPetal n c R) := by
  refine IsConnected.image ?_ _ fun t ht => (continuousAt_petalMap n c
    (lt_of_le_of_lt (by positivity) ht).le).continuousWithinAt
  rw [setOf_lt_re_add_abs_im]
  have hmem (s : ℝ) : ((1 / (R + 1) : ℝ) : ℂ) ∈ {t : ℂ | R * ‖t‖ ^ 2 < t.re + s * t.im} := by
    simp only [mem_ofPred_eq, norm_real, Real.norm_eq_abs, sq_abs, ofReal_re, ofReal_im, mul_zero,
      add_zero]
    rw [div_pow, one_pow, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ((convex_disc hR 1).isConnected ⟨_, hmem 1⟩).union ⟨_, hmem 1, hmem (-1)⟩
    ((convex_disc hR (-1)).isConnected ⟨_, hmem (-1)⟩)

private lemma isCompact_closedPetal (n : ℕ) (c : ℂ) (hR : 0 < R) :
    IsCompact (closedPetal n c R) := by
  refine IsCompact.image_of_continuousOn ?_ fun t ht => (continuousAt_petalMap n c
    (le_trans (by positivity) ht)).continuousWithinAt
  refine (isCompact_closedBall (0 : ℂ) (2 / R)).of_isClosed_subset
    (isClosed_le (by fun_prop) (by fun_prop)) fun t ht => ?_
  simpa using norm_le_of_mul_sq_le hR ht

private lemma closure_flowerPetal_subset (n : ℕ) (c : ℂ) (hR : 0 < R) :
    closure (flowerPetal n c R) ⊆ closedPetal n c R :=
  closure_minimal (image_mono fun _ (ht : _ < _) => ht.le) (isCompact_closedPetal n c hR).isClosed

/-- The closed petals shrink to `0` as `R → ∞`. -/
private lemma eventually_closedPetal_subset (hn : n ≠ 0) (c : ℂ) {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ R in atTop, closedPetal n c R ⊆ U := by
  have hcont := continuousAt_petalMap n c (t := 0) (by simp)
  rw [ContinuousAt, petalMap_zero hn] at hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont hU)
  have h2 : Tendsto (fun R : ℝ => 2 / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h2.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with R hRδ hR
  rintro _ ⟨t, ht, rfl⟩
  exact hball (by simpa using (norm_le_of_mul_sq_le hR ht).trans_lt hRδ)

/-- `0` lies in the closure of every petal. -/
theorem zero_mem_closure_flowerPetal (hn : n ≠ 0) (c : ℂ) (R : ℝ) :
    0 ∈ closure (flowerPetal n c R) := by
  have hcont := continuousAt_petalMap n c (t := 0) (by simp)
  rw [← petalMap_zero hn c]
  refine hcont.continuousWithinAt.mem_closure_image ?_
  have h0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h0 ?_
  have h1 : Tendsto (fun s : ℝ => R * s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero R)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds one_pos)] with s (hs : 0 < s) hs1
  simp only [norm_real, Real.norm_eq_abs, sq_abs, ofReal_re, ofReal_im, abs_zero, add_zero]
  nlinarith

/-! ### The coordinate on the model petals -/

section Coordinate

variable {a w z : ℂ}

/-- The coordinate `w = -1 / (n a z ^ n)` near `0`, in which a germ `z + a z ^ (n + 1) + ⋯` is close
to the translation by `1`. If `n a c ^ n = -1`, it is `(c / z) ^ n`, the coordinate `1 / t` of the
definition of `flowerPetal n c R`. -/
def petalCoord (n : ℕ) (a z : ℂ) : ℂ := (-(n * a * z ^ n))⁻¹

/-- The defining formula of `TauCeti.petalCoord`. -/
theorem petalCoord_def (n : ℕ) (a z : ℂ) : petalCoord n a z = (-(n * a * z ^ n))⁻¹ := by
  rw [petalCoord]

/-- The coordinate `TauCeti.petalCoord` takes the value `0` at `0`. -/
@[simp]
theorem petalCoord_zero (n : ℕ) (a : ℂ) : petalCoord n a 0 = 0 := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [petalCoord, *]

/-- The coordinate `TauCeti.petalCoord n a` vanishes only at `0`, unless `n = 0` or `a = 0`. -/
@[simp]
theorem petalCoord_eq_zero_iff : petalCoord n a z = 0 ↔ n = 0 ∨ a = 0 ∨ z = 0 := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [petalCoord, or_comm, *]

/-- The inverse `w ↦ c w ^ (-1 / n)` of `TauCeti.petalCoord` on the petals around `c`, for
`n a c ^ n = -1`. -/
def petalInv (n : ℕ) (c w : ℂ) : ℂ := c * w⁻¹ ^ (n⁻¹ : ℂ)

/-- The defining formula of `TauCeti.petalInv`. -/
theorem petalInv_def (n : ℕ) (c w : ℂ) : petalInv n c w = c * w⁻¹ ^ (n⁻¹ : ℂ) := by
  rw [petalInv]

/-- The inverse coordinate `TauCeti.petalInv` maps `0` to `0`. -/
@[simp]
theorem petalInv_zero (hn : n ≠ 0) (c : ℂ) : petalInv n c 0 = 0 := by
  rw [petalInv, inv_zero, petalMap_zero hn c]

/-- The inverse coordinate `TauCeti.petalInv n c` vanishes only at `0`, unless `c = 0`. -/
@[simp]
theorem petalInv_eq_zero_iff (hn : n ≠ 0) : petalInv n c w = 0 ↔ c = 0 ∨ w = 0 := by
  simp [petalInv, cpow_eq_zero_iff, hn]

/-- `TauCeti.petalInv` is a right inverse of the coordinate `TauCeti.petalCoord`. -/
@[simp]
theorem petalCoord_petalInv (hc : n * a * c ^ n = -1) (w : ℂ) :
    petalCoord n a (petalInv n c w) = w := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  rw [petalCoord, petalInv, mul_pow, cpow_nat_inv_pow _ hn,
    show -(n * a * (c ^ n * w⁻¹)) = w⁻¹ by linear_combination (-w⁻¹) * hc, inv_inv]

/-- On the petals around `c`, `TauCeti.petalInv` is a left inverse of the coordinate
`TauCeti.petalCoord`. -/
theorem petalInv_petalCoord_of_mem (hc : n * a * c ^ n = -1)
    (hz : z ∈ flowerPetal n c R) : petalInv n c (petalCoord n a z) = z := by
  obtain ⟨t, -, rfl⟩ := mem_flowerPetal.1 hz
  have ht : c * t ^ (n⁻¹ : ℂ) = petalInv n c t⁻¹ := by rw [petalInv, inv_inv]
  rw [ht, petalCoord_petalInv hc]

/-- `TauCeti.petalInv` maps the region `R < Re w + |Im w|`, and in particular the half-plane
`R < Re w` if `R ≥ 0`, into the petal `TauCeti.flowerPetal n c R`. -/
theorem petalInv_mem_flowerPetal (n : ℕ) (c : ℂ) (hw : w ≠ 0) (h : R < w.re + |w.im|) :
    petalInv n c w ∈ flowerPetal n c R :=
  mem_flowerPetal.2 ⟨w⁻¹, (lt_inv_re_add_abs_im_iff (inv_ne_zero hw)).1 (by rwa [inv_inv]), rfl⟩

/-- Conversely, `TauCeti.petalCoord` maps the petal `TauCeti.flowerPetal n c R` into the region
`R < Re w + |Im w|`. -/
theorem lt_petalCoord_re_add_abs_im_of_mem (hc : n * a * c ^ n = -1)
    (hz : z ∈ flowerPetal n c R) : R < (petalCoord n a z).re + |(petalCoord n a z).im| := by
  obtain ⟨t, ht, rfl⟩ := mem_flowerPetal.1 hz
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  rw [show c * t ^ (n⁻¹ : ℂ) = petalInv n c t⁻¹ by rw [petalInv, inv_inv],
    petalCoord_petalInv hc]
  exact (lt_inv_re_add_abs_im_iff ht0).2 ht

/-- For `n a c ^ n = -1`, the coordinate `TauCeti.petalCoord` maps the petal
`TauCeti.flowerPetal n c R` bijectively onto the region `R < Re w + |Im w|`, `w ≠ 0`, with inverse
`TauCeti.petalInv`. -/
theorem bijOn_petalCoord_flowerPetal (hc : n * a * c ^ n = -1) (R : ℝ) :
    BijOn (petalCoord n a) (flowerPetal n c R) {w | w ≠ 0 ∧ R < w.re + |w.im|} := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp [hn] at hc
  refine InvOn.bijOn (f' := petalInv n c) ⟨fun z hz => petalInv_petalCoord_of_mem hc hz,
    fun w _ => petalCoord_petalInv hc w⟩
    (fun z hz => ⟨fun h => ?_, lt_petalCoord_re_add_abs_im_of_mem hc hz⟩)
    fun w hw => petalInv_mem_flowerPetal n c hw.1 hw.2
  have h' := petalInv_petalCoord_of_mem hc hz
  rw [h, petalInv_zero hn c] at h'
  exact zero_notMem_flowerPetal hc0 R (h' ▸ hz)

/-- The norm of `TauCeti.petalInv n c w` is `‖c‖ ‖w‖ ^ (-1 / n)`. -/
@[simp]
theorem norm_petalInv (c w : ℂ) : ‖petalInv n c w‖ = ‖c‖ * ‖w‖ ^ (-(n : ℝ)⁻¹) := by
  rw [petalInv, norm_mul, show (n⁻¹ : ℂ) = ((n : ℝ)⁻¹ : ℝ) by push_cast; rfl, norm_cpow_real,
    norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-- The coordinate `TauCeti.petalCoord` is holomorphic away from `0`. -/
theorem differentiableAt_petalCoord (n : ℕ) (a : ℂ) (hz : z ≠ 0) :
    DifferentiableAt ℂ (petalCoord n a) z := by
  rcases eq_or_ne ((n : ℂ) * a) 0 with hna | hna
  · have h : petalCoord n a = fun _ => 0 := funext fun z => by
      rw [petalCoord, hna, zero_mul, neg_zero, inv_zero]
    rw [h]
    exact differentiableAt_const _
  exact (by fun_prop : DifferentiableAt ℂ (fun z => -(n * a * z ^ n)) z).inv (by simp [hna, hz])

/-- The inverse `TauCeti.petalInv` of the coordinate is holomorphic on the slit plane. -/
theorem differentiableAt_petalInv (n : ℕ) (c : ℂ) (hw : w ∈ slitPlane) :
    DifferentiableAt ℂ (petalInv n c) w := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hinv : w⁻¹ ∈ slitPlane := by
    have hns : 0 < normSq w := normSq_pos.2 hw0
    rw [mem_slitPlane_iff] at hw ⊢
    rw [inv_re, inv_im]
    rcases hw with h | h
    · exact .inl (div_pos h hns)
    · exact .inr (div_ne_zero (neg_ne_zero.2 h) hns.ne')
  exact ((differentiableAt_inv hw0).cpow_const hinv).const_mul c

end Coordinate

/-! ### How the model petals fit together -/

/-- A point `z` with `z ^ n = c ^ n * t`, `t` in the model region, lies in a petal around a vector
with the same `n`-th power as `c`. -/
private lemma exists_mem_flowerPetal_of_pow_eq (hn : n ≠ 0) {z t : ℂ} (hz : z ^ n = c ^ n * t)
    (ht : R * ‖t‖ ^ 2 < t.re + |t.im|) : ∃ d : ℂ, d ^ n = c ^ n ∧ z ∈ flowerPetal n d R := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hr : t ^ (n⁻¹ : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, ht0]
  refine ⟨z / t ^ (n⁻¹ : ℂ), ?_, t, ht, div_mul_cancel₀ z hr⟩
  rw [div_pow, cpow_nat_inv_pow t hn, hz, mul_div_cancel_right₀ _ ht0]

/-- Petals around two different vectors with the same `n`-th power are disjoint. -/
theorem disjoint_flowerPetal (hcd : c ^ n = d ^ n) (hne : c ≠ d) (R R' : ℝ) :
    Disjoint (flowerPetal n c R) (flowerPetal n d R') := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Set.disjoint_left]
    rintro _ ⟨t, -, rfl⟩ ⟨s, -, hst⟩
    exact hne (by simpa using hst.symm)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hne (pow_eq_zero_iff hn |>.1 (hcd.symm.trans (zero_pow hn))).symm
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨s, -, hst⟩
  have hts : s = t := by
    have h := congrArg (· ^ n) hst
    simp only [petalMap_pow hn, ← hcd] at h
    exact mul_left_cancel₀ (pow_ne_zero n hc) h
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  subst hts
  exact hne (mul_right_cancel₀ (by simp [cpow_eq_zero_iff, ht0]) hst).symm

private lemma neg_cpow_inv_of_im_pos {t : ℂ} (ht : 0 < t.im) :
    (-t) ^ (n⁻¹ : ℂ) = t ^ (n⁻¹ : ℂ) * exp (-(π * I * (n⁻¹ : ℂ))) := by
  rw [neg_cpow_of_arg_pos (arg_pos_iff.2 (.inl ht)), mul_comm]
  ring_nf

private lemma mul_exp_pow (hn : n ≠ 0) (c : ℂ) : (c * exp (π * I / n)) ^ n = -c ^ n := by
  simpa [mul_pow] using congrArg (c ^ n * ·) (exp_pi_mul_I_mul_div_pow 1 hn)

/-- For `t` in the upper half-plane, the points of the petals around `d` and `c` with parameters
`-t` and `t` coincide if and only if `d` is `c` turned by the angle `π / n`. -/
private lemma mul_neg_cpow_inv_eq_iff {t : ℂ} (ht : 0 < t.im) :
    d * (-t) ^ (n⁻¹ : ℂ) = c * t ^ (n⁻¹ : ℂ) ↔ d = c * exp (π * I / n) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hroot : t ^ (n⁻¹ : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, ht0]
  rw [neg_cpow_inv_of_im_pos ht, ← div_eq_mul_inv, exp_neg, mul_left_comm, mul_comm c,
    mul_right_inj' hroot, mul_inv_eq_iff_eq_mul₀ (exp_ne_zero _)]

/-- Two petals around vectors with opposite `n`-th powers meet if and only if their directions
form the angle `π / n`. -/
theorem flowerPetal_inter_nonempty_iff (hcd : d ^ n = -c ^ n) (hR : 0 ≤ R) :
    (flowerPetal n c R ∩ flowerPetal n d R).Nonempty ↔
      d = c * exp (π * I / n) ∨ c = d * exp (π * I / n) := by
  have hn : n ≠ 0 := by rintro rfl; norm_num at hcd
  rcases eq_or_ne c 0 with rfl | hc
  · obtain rfl : d = 0 := by simpa [hn] using hcd
    simpa using (isConnected_flowerPetal n 0 hR).nonempty
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, s, hs, hst⟩
    obtain rfl : s = -t := by
      have h := congrArg (· ^ n) hst
      simp only [petalMap_pow hn, hcd] at h
      exact mul_left_cancel₀ (pow_ne_zero n hc) (by linear_combination -h)
    simp only [mem_ofPred_eq, norm_neg, neg_re, neg_im, abs_neg] at ht hs
    have him : t.im ≠ 0 := fun h => by
      rw [h, abs_zero] at ht hs
      linarith [mul_nonneg hR (sq_nonneg ‖t‖)]
    rcases him.lt_or_gt with him | him
    · have h := mul_neg_cpow_inv_eq_iff (n := n) (c := d) (d := c) (t := -t) (by simpa using him)
      rw [neg_neg] at h
      exact .inr (h.1 hst.symm)
    · exact .inl ((mul_neg_cpow_inv_eq_iff him).1 hst)
  · -- For `t` on the positive imaginary axis both `t` and `-t` are in the model region.
    set t : ℂ := ((1 / (R + 1) : ℝ) : ℂ) * I with ht
    have hre : t.re = 0 := by simp [ht]
    have him : t.im = 1 / (R + 1) := by rw [ht, im_ofReal_mul, I_im, mul_one]
    have hnorm : ‖t‖ = 1 / (R + 1) := by
      rw [ht, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    have him0 : 0 < t.im := by rw [him]; positivity
    have hmem : R * ‖t‖ ^ 2 < t.re + |t.im| := by
      rw [hre, him, hnorm, zero_add, abs_of_pos (by positivity), div_pow, one_pow, mul_one_div,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmem' : R * ‖-t‖ ^ 2 < (-t).re + |(-t).im| := by
      simpa [hre] using hmem
    rintro (h | h)
    · exact ⟨_, ⟨t, hmem, rfl⟩, -t, hmem', (mul_neg_cpow_inv_eq_iff him0).2 h⟩
    · exact ⟨_, ⟨-t, hmem', rfl⟩, t, hmem, ((mul_neg_cpow_inv_eq_iff him0).2 h).symm⟩

/-- The petals around the vectors `d` with `d ^ n = c ^ n` or `d ^ n = -c ^ n` cover a punctured
disc around `0`. -/
theorem exists_mem_flowerPetal_or (hc : c ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (hzR : R * (‖z‖ / ‖c‖) ^ n < 1) :
    (∃ d : ℂ, d ^ n = c ^ n ∧ z ∈ flowerPetal n d R) ∨
      ∃ d : ℂ, d ^ n = -c ^ n ∧ z ∈ flowerPetal n d R := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact .inl ⟨z, by simp, 1, by simpa using hzR, by simp⟩
  set t : ℂ := (z / c) ^ n with ht
  have ht0 : 0 < ‖t‖ := by rw [norm_pos_iff]; positivity
  have hzt : z ^ n = c ^ n * t := by rw [ht, ← mul_pow, mul_div_cancel₀ z hc]
  have htR : R * ‖t‖ ^ 2 < ‖t‖ := by
    have h : ‖t‖ = (‖z‖ / ‖c‖) ^ n := by rw [ht, norm_pow, norm_div]
    rw [← h] at hzR
    nlinarith
  have hle := norm_le_abs_re_add_abs_im t
  rcases le_total 0 t.re with h | h
  · rw [abs_of_nonneg h] at hle
    exact .inl (exists_mem_flowerPetal_of_pow_eq hn hzt (htR.trans_le hle))
  · rw [abs_of_nonpos h] at hle
    have hcn := mul_exp_pow hn c
    obtain ⟨d, hd, hzd⟩ := exists_mem_flowerPetal_of_pow_eq (z := z) (R := R)
      (c := c * exp (π * I / n)) (t := -t) hn (by rw [hcn, hzt]; ring)
      (by simpa using htR.trans_le hle)
    exact .inr ⟨d, hd.trans hcn, hzd⟩

/-- The petal `flowerPetal n c R` contains, near `0`, the sector of opening `π / n` around `c`. -/
theorem mem_flowerPetal_of_abs_arg_lt (hc : c ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (hzR : R * (‖z‖ / ‖c‖) ^ n < 1) (harg : |arg (z / c)| < π / (2 * n)) :
    z ∈ flowerPetal n c R := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd harg (by simp)
  have hn0 : (0 : ℝ) < n := by positivity
  have harg' : |n * arg (z / c)| < π / 2 := by
    rw [abs_mul, Nat.abs_cast]
    calc (n : ℝ) * |arg (z / c)| < n * (π / (2 * n)) := by gcongr
      _ = π / 2 := by field_simp
  set t : ℂ := (z / c) ^ n with ht
  have hnorm : ‖t‖ = (‖z‖ / ‖c‖) ^ n := by rw [ht, norm_pow, norm_div]
  have ht0 : 0 < ‖t‖ := by rw [norm_pos_iff]; positivity
  have hre : 0 < t.re := by
    have h : t = (‖t‖ : ℂ) * exp ((n * arg (z / c) : ℝ) * I) := by
      conv_lhs => rw [ht, ← norm_mul_exp_arg_mul_I (z / c), mul_pow, ← exp_natCast_mul]
      rw [ht, norm_pow]
      push_cast
      ring_nf
    rw [h, re_ofReal_mul, exp_ofReal_mul_I_re]
    exact mul_pos ht0 (Real.cos_pos_of_mem_Ioo (abs_lt.1 harg'))
  refine ⟨t, ?_, ?_⟩
  · have hle := norm_le_abs_re_add_abs_im t
    rw [abs_of_pos hre] at hle
    rw [← hnorm] at hzR
    simp only [mem_ofPred_eq]
    nlinarith
  · have hlt : π / (2 * n) ≤ π / n := by
      gcongr
      linarith
    simp only [ht]
    rw [pow_cpow_nat_inv (by linarith [(abs_lt.1 harg).1]) (by linarith [(abs_lt.1 harg).2]),
      mul_div_cancel₀ z hc]

private lemma eventually_mul_div_pow_lt_one (hn : n ≠ 0) (c : ℂ) (R : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, R * (‖z‖ / ‖c‖) ^ n < 1 := by
  have h : ContinuousAt (fun z : ℂ => R * (‖z‖ / ‖c‖) ^ n) 0 := by fun_prop
  exact h.eventually (gt_mem_nhds (by simp [hn]))

/-! ### The dynamics of the germ -/

section Germ

variable {g : ℂ → ℂ} {a : ℂ} {N : Set ℂ}

/-- The dynamical estimate: near `0`, the germ increases `Re w + |Im w|`, `w = -1 / (n a z ^ n)`, by
at least `1 / 2`. -/
private lemma eventually_add_half_le (hn : n ≠ 0) (ha : a ≠ 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    ∀ᶠ z in 𝓝[≠] 0, ((-(n * a * z ^ n))⁻¹).re + |((-(n * a * z ^ n))⁻¹).im| + 1 / 2 ≤
      ((-(n * a * g z ^ n))⁻¹).re + |((-(n * a * g z ^ n))⁻¹).im| := by
  filter_upwards [(tendsto_inv_sub_inv_of_isLittleO_sub_add_mul_pow
    (Nat.cast_ne_zero.2 hn) ha hga).eventually
    (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
  rw [dist_eq_norm] at hz
  set w := (-(n * a * z ^ n))⁻¹
  set w' := (-(n * a * g z ^ n))⁻¹
  have hre := (abs_le.1 ((abs_re_le_norm (w' - w - 1)).trans hz.le)).1
  have him := (abs_im_le_norm (w' - w - 1)).trans hz.le
  simp only [sub_re, sub_im, one_re, one_im, sub_zero] at hre him
  have := abs_sub_abs_le_abs_sub w.im w'.im
  rw [abs_sub_comm] at this
  linarith

private lemma closedPetal_subset_insert (hn : n ≠ 0) (c : ℂ) {R R' : ℝ} (h : R < R') :
    closedPetal n c R' ⊆ insert 0 (flowerPetal n c R) := by
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · exact .inl (petalMap_zero hn c)
  · have : 0 < ‖t‖ := norm_pos_iff.2 ht0
    exact .inr ⟨t, (by gcongr : R * ‖t‖ ^ 2 < R' * ‖t‖ ^ 2).trans_le ht, rfl⟩

private lemma flowerPetal_subset_closedPetal (n : ℕ) (c : ℂ) (R : ℝ) :
    flowerPetal n c R ⊆ closedPetal n c R :=
  image_mono fun _ (ht : _ < _) => ht.le

/-- Near `0` the germ maps the closed petal of parameter `R` around each attracting vector into the
closed petal of parameter `R + 1 / 2` around the same vector. -/
private lemma eventually_mem_closedPetal_add_half
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    ∀ᶠ z in 𝓝 0, ∀ c : ℂ, n * a * c ^ n = -1 → ∀ R : ℝ, 0 < R → z ∈ closedPetal n c R →
      g z ∈ closedPetal n c (R + 1 / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hq := tendsto_div_self_of_isLittleO_sub_add_mul_pow hn hga
  have harg : Tendsto (fun z => |arg z|) (𝓝 1) (𝓝 0) := by
    simpa using (continuousAt_arg one_mem_slitPlane).tendsto.abs
  have hqn : Tendsto (fun z => (g z / z) ^ n) (𝓝[≠] 0) (𝓝 1) := by simpa using hq.pow n
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), |arg (g z / z)| < π / n :=
    (harg.comp hq).eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), |arg ((g z / z) ^ n)| < π / 4 :=
    (harg.comp hqn).eventually (gt_mem_nhds (by positivity))
  have h := eventually_nhdsWithin_iff.1 ((h1.and h2).and
    ((hq.eventually_ne one_ne_zero).and (eventually_add_half_le hn ha hga)))
  filter_upwards [h] with z hz c hc R hR
  rintro ⟨t, ht, rfl⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [petalMap_zero hn, map_zero_of_isLittleO_sub_add_mul_pow hga]
    exact ⟨0, by simp, petalMap_zero hn c⟩
  simp only [mem_ofPred_eq] at ht
  have hc0 : c ≠ 0 := by rintro rfl; simp [hn] at hc
  have hpos : 0 < t.re + |t.im| := lt_of_lt_of_le (by positivity) ht
  have hT (u : ℂ) : -(n * a * (c * u ^ (n⁻¹ : ℂ)) ^ n) = u := by
    rw [petalMap_pow hn]
    linear_combination (-u) * hc
  have hz0 : c * t ^ (n⁻¹ : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hc0, ht0]
  obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz hz0
  set z := c * t ^ (n⁻¹ : ℂ) with hzdef
  set q := g z / z with hqdef
  -- The root of `t * q ^ n` is `q` times the root of `t`, as the arguments are small.
  have hroot : (t * q ^ n) ^ (n⁻¹ : ℂ) = t ^ (n⁻¹ : ℂ) * q := by
    have h3 := abs_lt.1 (abs_arg_lt_of_pos hpos)
    have h4 := abs_lt.1 hz2
    rw [mul_cpow ⟨by linarith, by linarith⟩, pow_cpow_nat_inv (abs_lt.1 hz1).1 (abs_lt.1 hz1).2.le]
  have hgz : g z = c * (t * q ^ n) ^ (n⁻¹ : ℂ) := by
    rw [hroot, ← mul_assoc, ← hzdef, hqdef, mul_div_cancel₀ _ hz0]
  rw [hgz, hT, hT] at hz4
  refine ⟨t * q ^ n, ?_, hgz.symm⟩
  exact (le_inv_re_add_abs_im_iff (mul_ne_zero ht0 (pow_ne_zero n hz3))).1
    (((add_le_add_iff_right _).2 ((le_inv_re_add_abs_im_iff ht0).2 ht)).trans hz4)

/-- Let `g z = z + a z ^ (n + 1) + ⋯`, and let `N` be a neighbourhood of `0` whose image under `g`
is one too. If `c` is an attracting vector, normalized by `n * a * c ^ n = -1`, then for all large
`R` the petal `flowerPetal n c R` is an attracting petal of `g` at `0`. -/
theorem eventually_isAttractingPetal_flowerPetal (hc : n * a * c ^ n = -1)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1))
    (hN : N ∈ 𝓝 0) (hgN : g '' N ∈ 𝓝 0) :
    ∀ᶠ R in atTop, IsAttractingPetal g 0 N (flowerPetal n c R) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp [hn] at hc
  have hg0 := map_zero_of_isLittleO_sub_add_mul_pow hga
  filter_upwards [eventually_closedPetal_subset hn c
    (inter_mem (eventually_mem_closedPetal_add_half hga) (inter_mem hN hgN)),
    eventually_gt_atTop 0] with R hRU hR
  have hcl := closure_flowerPetal_subset n c hR
  have hstep {R' : ℝ} (hR' : R ≤ R') {z : ℂ} (hz : z ∈ closedPetal n c R') :
      g z ∈ closedPetal n c (R' + 1 / 2) := by
    refine (hRU ?_).1 c hc R' (hR.trans_le hR') hz
    exact closedPetal_anti n c hR' hz
  have hiter (k : ℕ) {z : ℂ} (hz : z ∈ closure (flowerPetal n c R)) :
      g^[k] z ∈ closedPetal n c (R + k / 2) := by
    induction k with
    | zero => simpa using hcl hz
    | succ k ih =>
      rw [iterate_succ_apply']
      have h := hstep (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) ih
      convert h using 2
      push_cast
      ring
  refine
    { isOpen := isOpen_flowerPetal hn hc0 hR.le
      isConnected := isConnected_flowerPetal n c hR.le
      isCompact_closure := (isCompact_closedPetal n c hR).of_isClosed_subset isClosed_closure hcl
      closure_subset := hcl.trans (hRU.trans inter_subset_right)
      mapsTo_closure := fun z hz =>
        closedPetal_subset_insert hn c (by linarith) (hstep le_rfl (hcl hz))
      iInter_image_iterate := ?_ }
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun k =>
    ⟨0, zero_mem_closure_flowerPetal hn c R, iterate_fixed hg0 k⟩))
  -- A point of the intersection lies in arbitrarily small closed petals.
  by_contra hy0
  have htend : Tendsto (fun k : ℕ => R + (k : ℝ) / 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  obtain ⟨k, hk⟩ := (htend.eventually (eventually_closedPetal_subset hn c
    (compl_singleton_mem_nhds (Ne.symm hy0)))).exists
  obtain ⟨z, hz, hzy⟩ := mem_iInter.1 hy k
  exact hk (hiter k hz) hzy

/-- Let `g z = z + a z ^ (n + 1) + ⋯`, and let `c` be an attracting vector, normalized by
`n * a * c ^ n = -1`. An orbit of `g` that converges to `0` without reaching it eventually stays in
one petal `flowerPetal n d R` around an attracting vector `d` with `d ^ n = c ^ n`, whatever `R`
is. -/
theorem exists_eventually_iterate_mem_flowerPetal (hc : n * a * c ^ n = -1)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) (R : ℝ) {z : ℂ}
    (hz : Tendsto (fun k => g^[k] z) atTop (𝓝 0)) (hz0 : ∀ k, g^[k] z ≠ 0) :
    ∃ d : ℂ, d ^ n = c ^ n ∧ ∀ᶠ k in atTop, g^[k] z ∈ flowerPetal n d R := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have hna : (n : ℂ) * a ≠ 0 := by rintro h; simp [h] at hc
  have ha : a ≠ 0 := right_ne_zero_of_mul hna
  have hz' : Tendsto (fun k => g^[k] z) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hz, .of_forall hz0⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hz'.eventually (eventually_add_half_le hn ha hga)).and
    (hz.eventually (eventually_mem_closedPetal_add_half hga)))
  set w : ℕ → ℂ := fun k => (-(n * a * (g^[k] z) ^ n))⁻¹
  -- The quantity `Re w + |Im w|` grows linearly along the orbit, so the orbit enters a petal.
  have hgrow (m : ℕ) : (w K).re + |(w K).im| + m / 2 ≤ (w (K + m)).re + |(w (K + m)).im| := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : (w (K + m)).re + |(w (K + m)).im| + 1 / 2 ≤
          (w (K + (m + 1))).re + |(w (K + (m + 1))).im| := by
        simpa only [w, ← add_assoc, iterate_succ_apply'] using (hK (K + m) (by lia)).1
      push_cast
      linarith
  set R' := max R 1
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (R' + 1 - ((w K).re + |(w K).im|)))
  set M := K + m
  have hM : R' + 1 < (w M).re + |(w M).im| := by linarith [hgrow m]
  have ht0 : -(n * a * (g^[M] z) ^ n) ≠ 0 := by simp [hna, hz0 M, neg_eq_zero]
  obtain ⟨d, hd, hMd⟩ := exists_mem_flowerPetal_of_pow_eq (c := c) (z := g^[M] z) (R := R' + 1) hn
    (by linear_combination (g^[M] z) ^ n * hc) ((lt_inv_re_add_abs_im_iff ht0).1 hM)
  -- From then on it stays in the petals around the same vector.
  have hstay (k : ℕ) : g^[M + k] z ∈ closedPetal n d (R' + 1) := by
    induction k with
    | zero => exact flowerPetal_subset_closedPetal n d _ hMd
    | succ k ih =>
      rw [← add_assoc, iterate_succ_apply']
      exact closedPetal_anti n d (by linarith) ((hK (M + k) (by lia)).2 d (hd ▸ hc) _
        (by linarith [le_max_right R 1]) ih)
  refine ⟨d, hd, eventually_atTop.2 ⟨M, fun k hk => ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact flowerPetal_anti n d (le_max_left R 1)
    ((closedPetal_subset_insert hn d (by linarith) (hstay j)).resolve_left (hz0 _))

/-- Let `g z = z + a z ^ (n + 1) + ⋯` be strictly differentiable at `0` and injective on a
neighbourhood `N` of `0`. If `c` is a repelling vector, normalized by `n * a * c ^ n = 1`, then for
all large `R` the petal `flowerPetal n c R` is a repelling petal of `g` at `0`. -/
theorem eventually_isRepellingPetal_flowerPetal (hc : n * a * c ^ n = 1)
    (hg : HasStrictDerivAt g (deriv g 0) 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1))
    (hN : N ∈ 𝓝 0) (hinj : InjOn g N) :
    ∀ᶠ R in atTop, IsRepellingPetal g 0 N (flowerPetal n c R) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have hh := hinj.leftInvOn_invFunOn
  simp only [hh.isRepellingPetal_iff]
  refine eventually_isAttractingPetal_flowerPetal (by linear_combination -hc)
    (isLittleO_sub_add_neg_mul_pow_of_leftInvOn hn hg hga hN hh) ?_ (by rwa [hh.image_image])
  exact map_nhds_zero_of_isLittleO_sub_add_mul_pow hn hg hga ▸ image_mem_map hN

/-! ### The flower -/

variable [NeZero n]

private lemma mul_stdAddChar_pow (c : ℂ) (j : ZMod n) : (c * ZMod.stdAddChar j) ^ n = c ^ n := by
  rw [mul_pow, AddChar.pow_char_eq_one n, mul_one]

/-- The vectors with the same `n`-th power as `c ≠ 0` are the rotations of `c` by the `n`-th roots
of unity. -/
private lemma exists_eq_mul_stdAddChar (hc : c ≠ 0) (hd : d ^ n = c ^ n) :
    ∃ j : ZMod n, d = c * ZMod.stdAddChar j := by
  obtain ⟨j, hj⟩ := ZMod.exists_stdAddChar_eq_of_pow_eq_one (z := d / c)
    (by rw [div_pow, hd, div_self (pow_ne_zero n hc)])
  exact ⟨j, by rw [hj, mul_div_cancel₀ d hc]⟩

private lemma mul_stdAddChar_ne_zero (hc : c ≠ 0) (j : ZMod n) : c * ZMod.stdAddChar j ≠ 0 :=
  mul_ne_zero hc (ZMod.stdAddChar.val_isUnit j).ne_zero

private lemma pairwise_disjoint_flowerPetal (hc : c ≠ 0) (R : ℝ) :
    Pairwise (Disjoint on fun j : ZMod n => flowerPetal n (c * ZMod.stdAddChar j) R) :=
  fun _ _ hij => disjoint_flowerPetal
    (by simp only [mul_stdAddChar_pow])
    (fun h => hij (ZMod.injective_stdAddChar (mul_left_cancel₀ hc h))) R R

/-- The petals around `c ζ ^ i` and around `c e^{π i / n} ζ ^ j`, `ζ = e^{2 π i / n}`, alternate. -/
private lemma inter_nonempty_iff_of_ne_zero (hc : c ≠ 0) (hR : 0 ≤ R) (i j : ZMod n) :
    (flowerPetal n (c * ZMod.stdAddChar i) R ∩
      flowerPetal n (c * exp (π * I / n) * ZMod.stdAddChar j) R).Nonempty ↔
      j = i ∨ j = i - 1 := by
  have hee : exp (π * I / n) * exp (π * I / n) = ZMod.stdAddChar (1 : ZMod n) := by
    rw [ZMod.stdAddChar_one_eq_exp, ← exp_add]
    ring_nf
  rw [flowerPetal_inter_nonempty_iff
    (by simp only [mul_stdAddChar_pow, mul_exp_pow (NeZero.ne n)]) hR]
  refine or_congr ?_ ?_
  · rw [mul_right_comm c, mul_left_inj' (exp_ne_zero _), mul_right_inj' hc,
      ZMod.injective_stdAddChar.eq_iff]
  · have h : c * exp (π * I / n) * ZMod.stdAddChar j * exp (π * I / n) =
        c * ZMod.stdAddChar (j + 1) := by
      rw [AddChar.map_add_eq_mul, ← hee]
      ring
    rw [h, mul_right_inj' hc, ZMod.injective_stdAddChar.eq_iff, eq_sub_iff_add_eq, eq_comm]

/-- The petals around `c ζ ^ j` and around `c e^{π i / n} ζ ^ j`, `ζ = e^{2 π i / n}`, fill a
punctured neighbourhood of `0`. -/
private lemma insert_iUnion_flowerPetal_mem_nhds (hc : c ≠ 0) (R : ℝ) :
    insert 0 ((⋃ j : ZMod n, flowerPetal n (c * ZMod.stdAddChar j) R) ∪
      ⋃ j : ZMod n, flowerPetal n (c * exp (π * I / n) * ZMod.stdAddChar j) R) ∈ 𝓝 (0 : ℂ) := by
  filter_upwards [eventually_mul_div_pow_lt_one (NeZero.ne n) c R] with z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact mem_insert 0 _
  refine .inr ?_
  rcases exists_mem_flowerPetal_or hc hz0 hz with ⟨d, hd, hzd⟩ | ⟨d, hd, hzd⟩
  · obtain ⟨j, rfl⟩ := exists_eq_mul_stdAddChar hc hd
    exact .inl (mem_iUnion.2 ⟨j, hzd⟩)
  · obtain ⟨j, rfl⟩ := exists_eq_mul_stdAddChar (mul_ne_zero hc (exp_ne_zero (π * I / n)))
      (hd.trans (mul_exp_pow (NeZero.ne n) c).symm)
    exact .inr (mem_iUnion.2 ⟨j, hzd⟩)

/-- **The Leau–Fatou flower, with explicit petals.** Let `g z = z + a z ^ (n + 1) + ⋯` be strictly
differentiable at `0` and injective on a neighbourhood `N` of `0`, and let `c` be an attracting
vector, normalized by `n * a * c ^ n = -1`. For all large `R` the petals `flowerPetal n (c ζ ^ j) R`
and `flowerPetal n (c e^{π i / n} ζ ^ j) R`, where `ζ = e^{2 π i / n}` and `j : ZMod n`, are the
attracting and the repelling petals of a flower of `g`. -/
theorem eventually_isLeauFatouFlower_flowerPetal (hc : n * a * c ^ n = -1)
    (hg : HasStrictDerivAt g (deriv g 0) 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1))
    (hN : N ∈ 𝓝 0) (hinj : InjOn g N) :
    ∀ᶠ R in atTop, IsLeauFatouFlower g 0 N
      (fun j : ZMod n => flowerPetal n (c * ZMod.stdAddChar j) R)
      (fun j : ZMod n => flowerPetal n (c * exp (π * I / n) * ZMod.stdAddChar j) R) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hc0 : c ≠ 0 := by rintro rfl; simp [hn] at hc
  have hgN : g '' N ∈ 𝓝 0 := map_nhds_zero_of_isLittleO_sub_add_mul_pow hn hg hga ▸ image_mem_map hN
  filter_upwards [eventually_all.2 fun j : ZMod n =>
      eventually_isAttractingPetal_flowerPetal (c := c * ZMod.stdAddChar j)
        (by rw [mul_stdAddChar_pow, hc]) hga hN hgN,
    eventually_all.2 fun j : ZMod n =>
      eventually_isRepellingPetal_flowerPetal (c := c * exp (π * I / n) * ZMod.stdAddChar j)
        (by rw [mul_stdAddChar_pow, mul_exp_pow hn]; linear_combination -hc) hg hga hN hinj,
    eventually_gt_atTop 0] with R hatt hrep hR
  exact
    { isAttractingPetal := hatt
      isRepellingPetal := hrep
      pairwise_disjoint_attracting := pairwise_disjoint_flowerPetal hc0 R
      pairwise_disjoint_repelling :=
        pairwise_disjoint_flowerPetal (mul_ne_zero hc0 (exp_ne_zero _)) R
      inter_nonempty_iff := inter_nonempty_iff_of_ne_zero hc0 hR.le
      insert_iUnion_mem_nhds := insert_iUnion_flowerPetal_mem_nhds hc0 R }

/-- **The Leau–Fatou flower theorem.** Let `g z = z + a z ^ (n + 1) + ⋯` with `n ≥ 1` and `a ≠ 0` be
strictly differentiable at `0`, for instance a holomorphic germ, and injective on a neighbourhood
`N` of `0`. Then `g` has a flower of `n` attracting petals `P j` and `n` repelling petals `P' j` in
`N`. None of the petals contains `0`, so `g` maps each `P j` into itself
(`TauCeti.IsAttractingPetal.mapsTo`). The petal `P j` contains near `0` a sector around an
attracting vector `v j`, one with `n * a * v j ^ n < 0`, and `P' j` a sector around a repelling
vector `v' j`, one with `n * a * v' j ^ n > 0`; the vectors are normalized so that these numbers are
`-1` and `1`, and as `v` and `v'` are injective every attracting and every repelling direction
occurs once. Every orbit that converges to `0` without reaching it eventually stays in one of the
attracting petals. -/
theorem exists_isLeauFatouFlower (ha : a ≠ 0) (hg : HasStrictDerivAt g (deriv g 0) 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1))
    (hN : N ∈ 𝓝 0) (hinj : InjOn g N) :
    ∃ (v v' : ZMod n → ℂ) (P P' : ZMod n → Set ℂ), IsLeauFatouFlower g 0 N P P' ∧
      (∀ j, 0 ∉ P j) ∧ (∀ j, 0 ∉ P' j) ∧
      Injective v ∧ (∀ j, n * a * v j ^ n = -1) ∧
      Injective v' ∧ (∀ j, n * a * v' j ^ n = 1) ∧
      (∀ᶠ z in 𝓝[≠] 0, ∀ j, |arg (z / v j)| < π / (2 * n) → z ∈ P j) ∧
      (∀ᶠ z in 𝓝[≠] 0, ∀ j, |arg (z / v' j)| < π / (2 * n) → z ∈ P' j) ∧
      ∀ z, Tendsto (fun k => g^[k] z) atTop (𝓝 0) → (∀ k, g^[k] z ≠ 0) →
        ∃ j, ∀ᶠ k in atTop, g^[k] z ∈ P j := by
  have hn : n ≠ 0 := NeZero.ne n
  obtain ⟨c, hcn⟩ : ∃ c : ℂ, c ^ n = -(n * a)⁻¹ := ⟨_, cpow_nat_inv_pow _ hn⟩
  have hc : n * a * c ^ n = -1 := by
    rw [hcn, mul_neg, mul_inv_cancel₀ (mul_ne_zero (NeZero.ne (n : ℂ)) ha)]
  have hc0 : c ≠ 0 := by rintro rfl; simp [hn] at hc
  have hce0 : c * exp (π * I / n) ≠ 0 := mul_ne_zero hc0 (exp_ne_zero _)
  obtain ⟨R, hR⟩ := (eventually_isLeauFatouFlower_flowerPetal hc hg hga hN hinj).exists
  have hinj {b : ℂ} (hb : b ≠ 0) : Injective fun j : ZMod n => b * ZMod.stdAddChar j :=
    (mul_right_injective₀ hb).comp ZMod.injective_stdAddChar
  have hsector {b : ℂ} (hb : b ≠ 0) : ∀ᶠ z in 𝓝[≠] 0, ∀ j : ZMod n,
      |arg (z / (b * ZMod.stdAddChar j))| < π / (2 * n) →
        z ∈ flowerPetal n (b * ZMod.stdAddChar j) R := by
    refine eventually_all.2 fun j => ?_
    filter_upwards [self_mem_nhdsWithin, (eventually_mul_div_pow_lt_one hn
      (b * ZMod.stdAddChar j) R).filter_mono nhdsWithin_le_nhds] with z hz hzR
    exact mem_flowerPetal_of_abs_arg_lt (mul_stdAddChar_ne_zero hb j) hz hzR
  refine ⟨_, _, _, _, hR, fun j => zero_notMem_flowerPetal (mul_stdAddChar_ne_zero hc0 j) R,
    fun j => zero_notMem_flowerPetal (mul_stdAddChar_ne_zero hce0 j) R, hinj hc0,
    fun j => by simp only [mul_stdAddChar_pow, hc], hinj hce0, fun j => ?_,
    hsector hc0, hsector hce0, fun z hz hz0 => ?_⟩
  · simp only [mul_stdAddChar_pow, mul_exp_pow hn]
    linear_combination -hc
  · obtain ⟨d, hd, hzd⟩ := exists_eventually_iterate_mem_flowerPetal hc hga R hz hz0
    obtain ⟨j, rfl⟩ := exists_eq_mul_stdAddChar hc0 hd
    exact ⟨j, hzd⟩

end Germ

end TauCeti
