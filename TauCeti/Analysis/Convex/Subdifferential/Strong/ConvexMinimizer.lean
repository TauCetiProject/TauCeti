/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Function.LowerBound
import TauCeti.Analysis.Convex.Function.Minimizer
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Topology.Order.IsLUB
import TauCeti.Topology.Semicontinuity.Sequences

/-!
# Minimizers of strongly convex extended-real functions

Let `f : H → EReal` be a function on a real inner product space that never takes the value `⊥`
and for which `f - μ/2 ‖·‖²` has a convex real epigraph,
`{(x, r) | f x - μ/2 ‖x‖² ≤ r}`. On its effective domain `{x | f x ≠ ⊤}` the real function
`x ↦ (f x).toReal` is then `μ`-strongly convex in Mathlib's sense (`StrongConvexOn`), and the
facts about real strongly convex functions transfer to `f`:

* every subgradient `y ∈ ∂f(x)` supports a paraboloid,
  `f x + ⟪x' - x, y⟫ + μ/2 ‖x' - x‖² ≤ f x'`;
* the subdifferential is `μ`-strongly monotone,
  `μ ‖x₁ - x₂‖² ≤ ⟪x₁ - x₂, y₁ - y₂⟫`;
* a minimizer `z` of `f` gives quadratic growth, `f z + μ/2 ‖x - z‖² ≤ f x`, so minimizers are
  unique when `μ > 0`;
* if `μ > 0`, the inverse of the subdifferential is `μ⁻¹`-Lipschitz,
  `‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ / μ` for `y₁ ∈ ∂f(x₁)` and `y₂ ∈ ∂f(x₂)`;
* on a Hilbert space, if `f` is lower semicontinuous and `μ > 0`, a minimizer exists: a
  minimizing sequence is Cauchy by strong convexity, and lower semicontinuity places its limit at
  the bottom. If moreover `f` is proper, then every `y` is a subgradient of `f` at exactly one
  point.

Of these, only the strong convexity of the real representative and the existence of a point with a
given subgradient take `f ≠ ⊥` as a hypothesis; the latter needs `f` to be proper, since a function
that takes the value `⊥`, or is `⊤` everywhere, has no subgradients. In the other results a
subgradient, or a minimizer at which `f ≠ ⊥`, forces `f` to avoid `⊥` everywhere, and a point where
`f = ⊥` is a minimizer. Uniqueness of the minimizer needs `f` to be proper, since the constants `⊥`
and `⊤` are minimized everywhere.

## Main results

* `TauCeti.strongConvexOn_toReal`: the real representative is strongly convex on the domain.
* `StrongConvexOn.convex_epigraph_coe_sub`: a strongly convex real function is strongly convex as
  an extended-real function.
* `TauCeti.strongConvex_add_inner_add_le_of_mem_subdifferential`: the supporting paraboloid.
* `TauCeti.strongConvex_le_inner_sub_of_mem_subdifferential`: strong monotonicity.
* `TauCeti.strongConvex_norm_sub_le_of_mem_subdifferential`: the inverse of the subdifferential
  is `μ⁻¹`-Lipschitz.
* `TauCeti.strongConvex_add_le_of_forall_le`: quadratic growth at a minimizer.
* `TauCeti.strongConvex_exists_forall_le`: existence of a minimizer on a Hilbert space.
* `TauCeti.strongConvex_existsUnique_mem_subdifferential`: every vector of a Hilbert space is a
  subgradient at exactly one point.
* `TauCeti.strongConvex_minimizer_spec`: existence and uniqueness of the minimizer, quadratic
  growth and strong monotonicity.
* `TauCeti.convex_epigraph_add_half_sq_norm_sub_sub`: adding `‖· - z‖² / 2` to a function with
  convex real epigraph gives a `1`-strongly convex function.
* `TauCeti.sub_mem_subdifferential_of_forall_le`: a minimizer `x` of `f + ‖· - z‖² / 2` at which
  `f` is finite, the proximal point of `z`, has `z - x ∈ ∂f(x)`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Corollary 11.17.
-/

public section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {μ : ℝ}

/-- If `f` never takes the value `⊥` and `f - μ/2 ‖·‖²` has a convex real epigraph, then the real
representative `x ↦ (f x).toReal` is `μ`-strongly convex on the effective domain of `f`. -/
theorem strongConvexOn_toReal (hbot : ∀ x, f x ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}) :
    StrongConvexOn {x | f x ≠ ⊤} μ fun x ↦ (f x).toReal := by
  rw [strongConvexOn_iff_convex]
  have hc := convexOn_toReal (f := fun x ↦ f x - ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) hconv
    (fun x ↦ by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.mpr ⟨hbot x, EReal.coe_ne_bot _⟩)
  have hdom : {x | f x - ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊤} = {x | f x ≠ ⊤} := by
    ext x
    simp only [mem_ofPred_eq, sub_eq_add_neg, ← EReal.coe_neg, ne_eq, EReal.add_coe_eq_top_iff]
  rw [hdom] at hc
  refine hc.congr fun x hx ↦ ?_
  simp only [EReal.toReal_sub hx (hbot x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe]

/-- If a real function `F` is `μ`-strongly convex on the whole space, then, as an extended-real
function, `F - μ/2 ‖·‖²` has a convex real epigraph. -/
theorem _root_.StrongConvexOn.convex_epigraph_coe_sub {F : H → ℝ}
    (hF : StrongConvexOn univ μ F) :
    Convex ℝ {p : H × ℝ | (F p.1 : EReal) - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  simpa only [EReal.coe_sub] using (strongConvexOn_iff_convex.1 hF).convex_epigraph_coe

section StrongConvex

variable (hconv : Convex ℝ {p : H × ℝ | f p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2})
include hconv

/-- The real form of the paraboloid supporting a subgradient. -/
private theorem toReal_add_inner_add_le {x y x' : H}
    (hy : y ∈ subdifferential (innerₗ H) f x) (hx' : f x' ≠ ⊤) :
    (f x).toReal + ⟪x' - x, y⟫ + μ / 2 * ‖x' - x‖ ^ 2 ≤ (f x').toReal := by
  have hs := strongConvexOn_toReal (apply_ne_bot_of_mem_subdifferential (innerₗ H) hy) hconv
  -- The tilted function `z ↦ (f z).toReal - ⟪z, y⟫` is minimized on the domain at `x`.
  have htilt : StrongConvexOn {x | f x ≠ ⊤} μ fun z ↦ (f z).toReal - ⟪z, y⟫ := by
    have h := hs.sub (((innerₗ H).flip y).concaveOn hs.1).uniformConcaveOn_zero
    simp only [add_zero] at h
    exact h
  have hmin : IsMinOn (fun z ↦ (f z).toReal - ⟪z, y⟫) {x | f x ≠ ⊤} x := fun z hz ↦ by
    have h := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy hz
    simp only [innerₗ_apply_apply, inner_sub_left] at h
    simp only [mem_ofPred_eq]
    linarith
  have h := htilt.mul_norm_sub_sq_le_sub_of_isMinOn
    (ne_top_of_mem_subdifferential (innerₗ H) hy) hmin hx'
  rw [norm_sub_rev] at h
  rw [inner_sub_left]
  linarith

/-- **A subgradient of a strongly convex function supports a paraboloid**: if
`f - μ/2 ‖·‖²` has a convex real epigraph and `y ∈ ∂f(x)`, then
`f x + ⟪x' - x, y⟫ + μ/2 ‖x' - x‖² ≤ f x'` for every `x'`. The subgradient already forces `f` to
avoid `⊥`. -/
theorem strongConvex_add_inner_add_le_of_mem_subdifferential {x y : H}
    (hy : y ∈ subdifferential (innerₗ H) f x) (x' : H) :
    f x + ((⟪x' - x, y⟫ + μ / 2 * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ f x' := by
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · rw [hx']
    exact le_top
  have hbot := apply_ne_bot_of_mem_subdifferential (innerₗ H) hy
  rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential (innerₗ H) hy) (hbot x),
    ← EReal.coe_toReal hx' (hbot x'), ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc]
  exact toReal_add_inner_add_le hconv hy hx'

/-- **Strong monotonicity of the subdifferential**: if `f - μ/2 ‖·‖²` has a convex real epigraph,
then `μ ‖x₁ - x₂‖² ≤ ⟪x₁ - x₂, y₁ - y₂⟫` for `y₁ ∈ ∂f(x₁)` and `y₂ ∈ ∂f(x₂)`. -/
theorem strongConvex_le_inner_sub_of_mem_subdifferential {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ subdifferential (innerₗ H) f x₁) (hy₂ : y₂ ∈ subdifferential (innerₗ H) f x₂) :
    μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, y₁ - y₂⟫ := by
  have h₁ := toReal_add_inner_add_le hconv hy₁ (ne_top_of_mem_subdifferential _ hy₂)
  have h₂ := toReal_add_inner_add_le hconv hy₂ (ne_top_of_mem_subdifferential _ hy₁)
  rw [← neg_sub x₁ x₂, norm_neg, inner_neg_left] at h₁
  rw [inner_sub_right]
  linarith

/-- **The inverse of the subdifferential is Lipschitz**: if `f - μ/2 ‖·‖²` has a convex real
epigraph and `μ > 0`, then `‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ / μ` for `y₁ ∈ ∂f(x₁)` and `y₂ ∈ ∂f(x₂)`. -/
theorem strongConvex_norm_sub_le_of_mem_subdifferential (hμ : 0 < μ) {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ subdifferential (innerₗ H) f x₁) (hy₂ : y₂ ∈ subdifferential (innerₗ H) f x₂) :
    ‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ / μ := by
  rcases (norm_nonneg (x₁ - x₂)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h := (strongConvex_le_inner_sub_of_mem_subdifferential hconv hy₁ hy₂).trans
    (real_inner_le_norm _ _)
  rw [le_div_iff₀ hμ]
  exact le_of_mul_le_mul_left (by linarith) h0

/-- **Quadratic growth at a minimizer**: if `f - μ/2 ‖·‖²` has a convex real epigraph and `z` is
a minimizer of `f`, then `f z + μ/2 ‖x - z‖² ≤ f x` for every `x`. -/
theorem strongConvex_add_le_of_forall_le {z : H} (hmin : ∀ x, f z ≤ f x) (x : H) :
    f z + ((μ / 2 * ‖x - z‖ ^ 2 : ℝ) : EReal) ≤ f x := by
  -- If the minimum is `⊥` there is nothing to prove; otherwise `f` never takes the value `⊥`.
  rcases eq_or_ne (f z) ⊥ with hzb | hzb
  · rw [hzb, EReal.bot_add]
    exact bot_le
  have hbot (y : H) : f y ≠ ⊥ := ne_bot_of_le_ne_bot hzb (hmin y)
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · rw [hx]
    exact le_top
  have hz : f z ≠ ⊤ := ne_top_of_le_ne_top hx (hmin x)
  have hmin' : IsMinOn (fun x ↦ (f x).toReal) {x | f x ≠ ⊤} z := fun x hx ↦
    EReal.toReal_le_toReal (hmin x) (hbot z) hx
  have h := (strongConvexOn_toReal hbot hconv).mul_norm_sub_sq_le_sub_of_isMinOn hz hmin' hx
  rw [← EReal.coe_toReal hz (hbot z), ← EReal.coe_toReal hx (hbot x), ← EReal.coe_add,
    EReal.coe_le_coe_iff, norm_sub_rev]
  linarith

/-- A lower semicontinuous function `f` with `f - μ/2 ‖·‖²` of convex real epigraph attains its
infimum on a Hilbert space when `μ > 0`. -/
theorem strongConvex_exists_forall_le [CompleteSpace H] (hlsc : LowerSemicontinuous f)
    (hμ : 0 < μ) : ∃ z, ∀ x, f z ≤ f x := by
  -- A point where `f = ⊥` is a minimizer, and so is every point if `f ≡ ⊤`.
  by_cases hb : ∃ z, f z = ⊥
  · obtain ⟨z, hz⟩ := hb
    exact ⟨z, fun x ↦ hz ▸ bot_le⟩
  have hbot (x : H) : f x ≠ ⊥ := fun hx ↦ hb ⟨x, hx⟩
  by_cases hdom : ∃ x, f x ≠ ⊤
  swap
  · refine ⟨0, fun x ↦ ?_⟩
    rw [not_exists_not.1 hdom x]
    exact le_top
  set s := {x | f x ≠ ⊤}
  set F := fun x ↦ (f x).toReal
  have hs := strongConvexOn_toReal hbot hconv
  obtain ⟨x₀, hx₀⟩ := hdom
  -- Lower semicontinuity bounds `F` below near `x₀`, hence on the whole domain.
  have hlow : ∀ᶠ y in 𝓝[s] x₀, F x₀ - 1 ≤ F y := by
    have hlt : ((F x₀ - 1 : ℝ) : EReal) < f x₀ := by
      rw [← EReal.coe_toReal hx₀ (hbot x₀)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    have h := hlsc x₀ _ hlt
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hys
    rw [← EReal.coe_toReal hys (hbot y)] at hy
    exact (EReal.coe_lt_coe_iff.1 hy).le
  have hbdd := hs.bddBelow_image_of_eventually_le hμ hx₀ hlow
  obtain ⟨u, hu, -, hulim⟩ := exists_seq_forall_mem_and_tendsto_sInf ⟨x₀, hx₀⟩ hbdd
  have hlower : ∀ z ∈ s, sInf (F '' s) ≤ F z := fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩
  have hmod : ∀ r > (0 : ℝ), 0 < μ / 2 * r ^ 2 := fun r hr ↦ by positivity
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hs.cauchySeq_of_tendsto_comp hmod hlower hu
    hulim)
  -- The limit lies at the bottom: `f z ≤ sInf (F '' s)`.
  have hflim : Tendsto (fun n ↦ f (u n)) atTop (𝓝 ((sInf (F '' s) : ℝ) : EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto _).comp hulim).congr' ?_
    exact Eventually.of_forall fun n ↦ EReal.coe_toReal (hu n) (hbot _)
  have hfz := hlsc.seqLowerSemicontinuous.le_of_tendsto hz hflim
  refine ⟨z, fun x ↦ hfz.trans ?_⟩
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · rw [hx]
    exact le_top
  rw [← EReal.coe_toReal hx (hbot x)]
  exact EReal.coe_le_coe_iff.2 (hlower x hx)

/-- **The subdifferential of a strongly convex function is onto, with a single-valued inverse**: if
`f` is a proper lower semicontinuous function on a Hilbert space and `f - μ/2 ‖·‖²` has a convex
real epigraph for some `μ > 0`, then every `y` is a subgradient of `f` at exactly one point. -/
theorem strongConvex_existsUnique_mem_subdifferential [CompleteSpace H] (hbot : ∀ x, f x ≠ ⊥)
    (hdom : ∃ x, f x ≠ ⊤) (hlsc : LowerSemicontinuous f) (hμ : 0 < μ) (y : H) :
    ∃! x, y ∈ subdifferential (innerₗ H) f x := by
  -- The point is the minimizer of the tilted function `g = f - ⟪·, y⟫`.
  set g : H → EReal := fun x ↦ f x + ((innerₗ H x (-y) + 0 : ℝ) : EReal) with hg
  have hgconv : Convex ℝ {p : H × ℝ | g p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simpa only [hg, sub_eq_add_neg, add_right_comm] using
      (convex_epigraph_add_affine_iff (f := fun x ↦ f x - ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
        (innerₗ H) (-y) 0).2 hconv
  have hglsc : LowerSemicontinuous g :=
    hlsc.add' (continuous_coe_real_ereal.comp
      ((continuous_innerₗ_apply_left (-y)).add continuous_const)).lowerSemicontinuous fun x ↦
        EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  obtain ⟨x, hx⟩ := strongConvex_exists_forall_le hgconv hglsc hμ
  have hgx : g x ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hdom
    exact ne_top_of_le_ne_top (by rwa [hg, ne_eq, EReal.add_coe_eq_top_iff]) (hx x₀)
  have hgb : g x ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hbot x, EReal.coe_ne_bot _⟩
  have h0 : (0 : H) ∈ subdifferential (innerₗ H) g x :=
    (mem_subdifferential_iff _).2 ⟨hgb, hgx, fun x' ↦ by
      rw [map_zero, EReal.coe_zero, add_zero]
      exact hx x'⟩
  have hy : y ∈ subdifferential (innerₗ H) f x := by
    rwa [hg, mem_subdifferential_add_affine_iff, zero_sub, neg_neg] at h0
  refine ⟨x, hy, fun x' hx' ↦ ?_⟩
  have h := strongConvex_norm_sub_le_of_mem_subdifferential hconv hμ hx' hy
  rwa [sub_self, norm_zero, zero_div, norm_le_zero_iff, sub_eq_zero] at h

end StrongConvex

/-- **Minimizers of strongly convex functions.** Let `f` be a proper lower semicontinuous
function on a real Hilbert space, never `⊥`, with `f - μ/2 ‖·‖²` of convex real epigraph for some
`μ > 0`. Then `f` has a unique minimizer `z`, it grows quadratically away from it,
`f z + μ/2 ‖x - z‖² ≤ f x`, and its subdifferential is `μ`-strongly monotone,
`μ ‖x₁ - x₂‖² ≤ ⟪x₁ - x₂, y₁ - y₂⟫`. -/
theorem strongConvex_minimizer_spec [CompleteSpace H] (hbot : ∀ x, f x ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2})
    (hdom : ∃ x, f x ≠ ⊤) (hlsc : LowerSemicontinuous f) (hμ : 0 < μ) :
    (∃! z, ∀ x, f z ≤ f x) ∧
      (∀ z, (∀ x, f z ≤ f x) → ∀ x, f z + ((μ / 2 * ‖x - z‖ ^ 2 : ℝ) : EReal) ≤ f x) ∧
      ∀ x₁ x₂ y₁ y₂ : H, y₁ ∈ subdifferential (innerₗ H) f x₁ →
        y₂ ∈ subdifferential (innerₗ H) f x₂ → μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, y₁ - y₂⟫ := by
  -- A minimizer is finite, since some value of `f` is.
  have hfin {z : H} (hz : ∀ x, f z ≤ f x) : f z ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hdom
    exact ne_top_of_le_ne_top hx (hz x)
  have hgrowth (z : H) (hz : ∀ x, f z ≤ f x) (x : H) :
      f z + ((μ / 2 * ‖x - z‖ ^ 2 : ℝ) : EReal) ≤ f x :=
    strongConvex_add_le_of_forall_le hconv hz x
  refine ⟨?_, hgrowth, fun x₁ x₂ y₁ y₂ ↦ strongConvex_le_inner_sub_of_mem_subdifferential hconv⟩
  obtain ⟨z, hz⟩ := strongConvex_exists_forall_le hconv hlsc hμ
  refine ⟨z, hz, fun w hw ↦ ?_⟩
  -- Two minimizers have the same value, so the growth bound forces them to coincide.
  have h := hgrowth z hz w
  rw [← le_antisymm (hz w) (hw z), ← EReal.coe_toReal (hfin hz) (hbot z), ← EReal.coe_add,
    EReal.coe_le_coe_iff, add_le_iff_nonpos_right] at h
  have h0 : ‖w - z‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖w - z‖]) (sq_nonneg _)
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0

/-! ### Proximal points -/

/-- If `f : H → EReal` has a convex real epigraph, then for every `z : H` the function
`g = f + ‖· - z‖² / 2` is `1`-strongly convex in the sense that `g - ‖·‖² / 2` has a convex real
epigraph. -/
theorem convex_epigraph_add_half_sq_norm_sub_sub (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (z : H) :
    Convex ℝ {p : H × ℝ | f p.1 + ((‖p.1 - z‖ ^ 2 / 2 : ℝ) : EReal) -
      ((1 / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  -- The difference `‖w - z‖² / 2 - ‖w‖² / 2 = ⟪w, -z⟫ + ‖z‖² / 2` is affine in `w`.
  have h (w : H) : f w + ((‖w - z‖ ^ 2 / 2 : ℝ) : EReal) - ((1 / 2 * ‖w‖ ^ 2 : ℝ) : EReal) =
      f w + ((innerₗ H w (-z) + ‖z‖ ^ 2 / 2 : ℝ) : EReal) := by
    rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, innerₗ_apply_apply,
      inner_neg_right, norm_sub_sq_real]
    congr 2
    ring
  simp only [h]
  exact (convex_epigraph_add_affine_iff (innerₗ H) (-z) _).2 hf

/-- **The proximal point is a subgradient step.** If `f` has a convex real epigraph and `x`, at
which `f` is finite, minimizes `f + ‖· - z‖² / 2`, then `z - x` is a subgradient of `f` at `x`. -/
theorem sub_mem_subdifferential_of_forall_le (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    {x z : H} (hxb : f x ≠ ⊥) (hxt : f x ≠ ⊤)
    (hmin : ∀ w, f x + ((‖x - z‖ ^ 2 / 2 : ℝ) : EReal) ≤ f w + ((‖w - z‖ ^ 2 / 2 : ℝ) : EReal)) :
    z - x ∈ subdifferential (innerₗ H) f x := by
  refine (mem_subdifferential_iff _).2 ⟨hxb, hxt, fun y ↦ ?_⟩
  -- Quadratic growth of the `1`-strongly convex function `f + ‖· - z‖² / 2` at its minimizer.
  have hg := strongConvex_add_le_of_forall_le
    (f := fun w ↦ f w + ((‖w - z‖ ^ 2 / 2 : ℝ) : EReal))
    (convex_epigraph_add_half_sq_norm_sub_sub hf z) hmin y
  have hn : ‖y - z‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * ⟪y - x, x - z⟫ + ‖x - z‖ ^ 2 := by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have hi : ⟪y - x, z - x⟫ = -⟪y - x, x - z⟫ := by rw [← inner_neg_right, neg_sub]
  lift f x to ℝ using ⟨hxt, hxb⟩ with r
  generalize f y = t at hg ⊢
  induction t with
  | bot =>
    rw [EReal.bot_add, le_bot_iff, ← EReal.coe_add, ← EReal.coe_add] at hg
    exact absurd hg (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hg
    rw [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

end TauCeti
