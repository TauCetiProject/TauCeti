/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Eps
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Sum.Basic
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# The Brøndsted–Rockafellar theorem

The **Brøndsted–Rockafellar theorem** says that `ε`-subgradients
(`TauCeti.epsSubdifferential`) are close to subgradients: for a convex, lower semicontinuous `f`
on a complete seminormed real space (for instance a real Banach space), an `ε`-subgradient `y₀`
at `x₀` and `r > 0`, there are `x` with `‖x - x₀‖ ≤ r` and a subgradient `y ∈ ∂f(x)` with
`‖y - y₀‖ ≤ ε / r`. Combined with the existence of `ε`-subgradients for positive `ε` at every
point of the effective domain, this gives the density of the points where `f` has a subgradient
in the effective domain when `f` never takes the value `⊥`.

The proof applies Ekeland's variational principle to `f - y₀`, whose `ε`-minimizer is `x₀`, with
weight `ε / r`. The resulting point `x` minimizes `f - y₀ + (ε / r) ‖· - x‖`, and the sum rule
for subdifferentials, applicable because the norm is continuous, splits `0` into a subgradient
`y` of `f` at `x` and a subgradient of `-y₀ + (ε / r) ‖· - x‖`, which forces `‖y - y₀‖ ≤ ε / r`.

## Main results

* `Convex.exists_mem_subdifferential_norm_sub_le`: a minimizer of `f - y₀ + c ‖· - z‖` carries a
  subgradient of `f` within `c` of `y₀`.
* `Convex.exists_mem_subdifferential_near`: the Brøndsted–Rockafellar theorem.
* `Convex.exists_mem_subdifferential_le_add`: near every point where `f` is finite there is a point
  with a subgradient at which `f` is not much larger.
* `Convex.exists_mem_subdifferential_lt_add`: `f` is the supremum of the affine functions
  `f x + y (· - x)` with `y ∈ ∂f(x)`.
* `Convex.setOf_ne_top_subset_closure_setOf_subdifferential_nonempty`: density of the
  subdifferential domain in the effective domain.
* `Convex.le_of_subdifferential_nonempty_imp_le`: a lower semicontinuous function that is at most
  `f` wherever `f` has a subgradient is at most `f` everywhere.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Encyclopedia of Mathematics and its Applications 109, Cambridge University
  Press, 2010, Theorem 4.3.2, p. 162.
* A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex functions*,
  Proc. Amer. Math. Soc. 16 (1965), 605–611.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `z` minimizes `f - y₀ + c ‖· - z‖` for a convex `f` finite at `z` and `c ≥ 0`, then `f` has
a subgradient `y` at `z` with `‖y - y₀‖ ≤ c`. -/
theorem _root_.Convex.exists_mem_subdifferential_norm_sub_le {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {z : E} (hbot : f z ≠ ⊥) (htop : f z ≠ ⊤)
    {y₀ : StrongDual ℝ E} {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ w, f z + ((-y₀ z : ℝ) : EReal) ≤ f w + ((-y₀ w + c * ‖w - z‖ : ℝ) : EReal)) :
    ∃ y ∈ subdifferential (topDualPairing ℝ E).flip f z, ‖y - y₀‖ ≤ c := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, f z = b := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  -- `z` minimizes `f + g`, so `0 ∈ ∂(f + g)(z) = ∂f(z) + ∂g(z)`.
  set g : E → ℝ := fun w ↦ -y₀ w + c * ‖w - z‖
  have hd := (convexOn_univ_dist z).smul hc
  simp only [dist_eq_norm] at hd
  have hg : ConvexOn ℝ univ g := ((-(y₀ : E →ₗ[ℝ] ℝ)).convexOn convex_univ).add hd
  have h0 : (0 : StrongDual ℝ E) ∈
      subdifferential (topDualPairing ℝ E).flip (f + Real.toEReal ∘ g) z := by
    refine (mem_subdifferential_iff _).2 ⟨?_, ?_, fun w ↦ ?_⟩
    · simp [hb, ← EReal.coe_add]
    · simp [hb, ← EReal.coe_add]
    · simpa [g] using hmin w
  rw [subdifferential_add_of_continuousAt hf hg.convex_epigraph_coe htop (EReal.coe_ne_top _)
    (continuous_coe_real_ereal.comp (by fun_prop)).continuousAt z] at h0
  obtain ⟨y, hy, u, hu, hyu⟩ := h0
  refine ⟨y, hy, ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_⟩
  -- The subgradient inequality for `u = -y` at `z ± v` bounds `(y - y₀) v` on both sides.
  have h₁ := (mem_subdifferential_coe_iff _ g).1 hu (z + v)
  have h₂ := (mem_subdifferential_coe_iff _ g).1 hu (z - v)
  rw [eq_neg_of_add_eq_zero_right hyu] at h₁ h₂
  simp [g] at h₁ h₂
  rw [sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **The Brøndsted–Rockafellar theorem.** Let `f` be a convex, lower semicontinuous function on
a complete seminormed real space, such as a real Banach space, and let `y₀` be an
`ε`-subgradient of `f` at `x₀`. For every `r > 0` there are a point `x` with `‖x - x₀‖ ≤ r` and a
subgradient `y` of `f` at `x` with `‖y - y₀‖ ≤ ε / r`. -/
theorem _root_.Convex.exists_mem_subdifferential_near [CompleteSpace E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {ε r : ℝ}
    (hr : 0 < r) {x₀ : E}
    {y₀ : StrongDual ℝ E} (hy₀ : y₀ ∈ epsSubdifferential (topDualPairing ℝ E).flip ε f x₀) :
    ∃ x : E, ∃ y : StrongDual ℝ E, y ∈ subdifferential (topDualPairing ℝ E).flip f x ∧
      ‖x - x₀‖ ≤ r ∧ ‖y - y₀‖ ≤ ε / r := by
  have hbot := apply_ne_bot_of_mem_epsSubdifferential _ hy₀
  have hε := nonneg_of_mem_epsSubdifferential _ hy₀
  obtain ⟨hx₀bot, hx₀top, hy₀⟩ := (mem_epsSubdifferential_iff _).1 hy₀
  -- `x₀` is an `ε`-minimizer of `φ = f - y₀`.
  set φ : E → EReal := fun x ↦ f x + ((-y₀ x : ℝ) : EReal)
  have hφ : LowerSemicontinuous φ :=
    hlsc.ereal_add (continuous_coe_real_ereal.comp y₀.continuous.neg).lowerSemicontinuous
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x₀ = a := ⟨_, (EReal.coe_toReal hx₀top hx₀bot).symm⟩
  have hmin (x : E) : φ x₀ ≤ φ x + ε := by
    rcases eq_or_ne (f x) ⊤ with hx | hx
    · simp [φ, hx]
    obtain ⟨b, hb⟩ : ∃ b : ℝ, f x = b := ⟨_, (EReal.coe_toReal hx (hbot x)).symm⟩
    have h := hy₀ x
    rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    simp only [φ, ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [LinearMap.flip_apply, topDualPairing_apply, map_sub] at h
    linarith
  have hφx₀ : φ x₀ ≠ ⊤ := by
    simpa only [φ, ne_eq, EReal.add_coe_eq_top_iff] using hx₀top
  obtain ⟨z, hzd, hzφ, hzmin⟩ := hφ.exists_dist_le_and_le_add_mul_dist hr hmin
  have hfz : f z ≠ ⊤ := by
    simpa only [φ, ne_eq, EReal.add_coe_eq_top_iff] using ne_top_of_le_ne_top hφx₀ hzφ
  obtain ⟨y, hy, hyy₀⟩ := hf.exists_mem_subdifferential_norm_sub_le (hbot z) hfz
    (div_nonneg hε hr.le) fun w ↦ by
      have h := hzmin w
      rwa [add_assoc, ← EReal.coe_add, dist_eq_norm] at h
  exact ⟨z, y, hy, by rwa [← dist_eq_norm], hyy₀⟩

/-- **Approximation by points with a subgradient.** Let `f` be a convex, lower semicontinuous
function on a complete seminormed real space, finite at `p`. For every `δ > 0` there are a point
`x` within `δ` of `p` and a subgradient `y` of `f` at `x` with `f x ≤ f p + δ` and
`|y (x - p)| ≤ δ`. -/
theorem _root_.Convex.exists_mem_subdifferential_le_add [CompleteSpace E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {p : E}
    (hbot : f p ≠ ⊥) (htop : f p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : E, ∃ y ∈ subdifferential (topDualPairing ℝ E).flip f x,
      ‖x - p‖ ≤ δ ∧ f x ≤ f p + δ ∧ |y (x - p)| ≤ δ := by
  -- Apply the theorem to a `δ / 2`-subgradient `u` at `p`, with a radius that is small
  -- compared with `(1 + ‖u‖)⁻¹`.
  obtain ⟨u, hu⟩ := hf.epsSubdifferential_nonempty hlsc hbot htop (half_pos hδ)
  have hu1 : 0 < 1 + ‖u‖ := by positivity
  set r := δ / 2 / (1 + ‖u‖)
  have hr : 0 < r := by positivity
  have hru : r * (1 + ‖u‖) = δ / 2 := div_mul_cancel₀ _ hu1.ne'
  obtain ⟨x, y, hy, hxp, hyu⟩ := hf.exists_mem_subdifferential_near hlsc hr hu
  have hyn : ‖y‖ ≤ ‖u‖ + δ / 2 / r := by linarith [norm_le_norm_add_norm_sub' y u]
  have hyxp : |y (x - p)| ≤ δ :=
    calc |y (x - p)| ≤ ‖y‖ * ‖x - p‖ := y.le_opNorm _
      _ ≤ (‖u‖ + δ / 2 / r) * r := by gcongr
      _ = ‖u‖ * r + δ / 2 := by rw [add_mul, div_mul_cancel₀ _ hr.ne']
      _ ≤ δ := by linarith
  refine ⟨x, y, hy, hxp.trans (by nlinarith [mul_nonneg hr.le (norm_nonneg u)]), ?_, hyxp⟩
  -- The subgradient inequality at `p` reads `f x + y (p - x) ≤ f p`.
  have hxtop := ne_top_of_mem_subdifferential _ hy
  have h := toReal_add_le_toReal_of_mem_subdifferential _ hy htop
  rw [LinearMap.flip_apply, topDualPairing_apply, ← neg_sub x p, map_neg] at h
  rw [← EReal.coe_toReal hxtop (ne_bot_of_mem_subdifferential _ hy),
    ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [(abs_le.1 hyxp).2]

/-- **A closed convex function is the supremum of its supporting affine functions.** Let `f` be a
convex, lower semicontinuous function on a complete seminormed real space that never takes the value
`⊥` and is not identically `⊤`. For every real `r < f w` there is a subgradient `y` of `f` at some
point `x` with `r < f x + y (w - x)`. The value `f w = ⊤` is allowed. -/
theorem _root_.Convex.exists_mem_subdifferential_lt_add [CompleteSpace E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤) {w : E} {r : ℝ} (hr : (r : EReal) < f w) :
    ∃ x : E, ∃ y ∈ subdifferential (topDualPairing ℝ E).flip f x,
      (r : EReal) < f x + (y (w - x) : EReal) := by
  -- Take an affine minorant `ℓ + c` of `f` with `ℓ w + c = t > r`.
  obtain ⟨t, hrt, htw⟩ := EReal.lt_iff_exists_real_btwn.1 hr
  rw [EReal.coe_lt_coe_iff] at hrt
  obtain ⟨ℓ, c, hle, hℓw⟩ := exists_affine_le_of_lt hf hlsc hbot htw
  -- Its slope is an `ε`-subgradient at some `p`; perturb it at the scale of `‖w - p‖`.
  set ε := (t - r) / 3 with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨p, hp⟩ := exists_mem_epsSubdifferential_of_forall_add_le (topDualPairing ℝ E).flip
    (y := ℓ) hle hdom hε
  set R := ‖w - p‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨x, y, hy, hxp, hyℓ⟩ := hf.exists_mem_subdifferential_near hlsc hR hp
  refine ⟨x, y, hy, lt_of_lt_of_le ?_ (add_le_add_left (hle x) _)⟩
  have hwx : ‖w - x‖ ≤ 2 * R := by
    have := norm_sub_le_norm_sub_add_norm_sub w p x
    rw [norm_sub_rev p x] at this
    linarith
  have hdiff : |(y - ℓ) (w - x)| ≤ 2 * ε :=
    calc |(y - ℓ) (w - x)| ≤ ‖y - ℓ‖ * ‖w - x‖ := (y - ℓ).le_opNorm _
      _ ≤ ε / R * (2 * R) := by gcongr
      _ = 2 * ε := by field_simp
  rw [sub_apply] at hdiff
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
  linarith [(abs_le.1 hdiff).1, map_sub ℓ w x]

/-- The domain of the subdifferential of a lower semicontinuous convex function on a complete
seminormed real space, such as a real Banach space, is dense in its effective domain, provided
the function never takes the value `⊥`. -/
theorem _root_.Convex.setOf_ne_top_subset_closure_setOf_subdifferential_nonempty
    [CompleteSpace E] {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    {x | f x ≠ ⊤} ⊆ closure {x | (subdifferential (topDualPairing ℝ E).flip f x).Nonempty} := by
  intro x hx
  refine Metric.mem_closure_iff.2 fun r hr ↦ ?_
  obtain ⟨z, u, hu, hz, _⟩ := hf.exists_mem_subdifferential_le_add hlsc (hbot x) hx (half_pos hr)
  exact ⟨z, ⟨u, hu⟩, by rw [dist_comm, dist_eq_norm]; exact hz.trans_lt (half_lt_self hr)⟩

/-- **Comparison on the subdifferential domain.** Let `f` be a convex, lower semicontinuous function
on a complete seminormed real space that never takes the value `⊥`. A lower semicontinuous function
that is at most `f` at every point where `f` has a subgradient is at most `f` everywhere. -/
theorem _root_.Convex.le_of_subdifferential_nonempty_imp_le [CompleteSpace E] {f h : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) (hh : LowerSemicontinuous h)
    (hle : ∀ x, (subdifferential (topDualPairing ℝ E).flip f x).Nonempty → h x ≤ f x) :
    h ≤ f := by
  intro p
  by_contra! hlt
  -- Near `p` the function `h` exceeds a real `c > f p`, but `f` has subgradients at points
  -- arbitrarily close to `p` where its value is below `c`.
  obtain ⟨m, hm⟩ : ∃ m : ℝ, f p = m := ⟨_, (EReal.coe_toReal hlt.ne_top (hbot p)).symm⟩
  obtain ⟨c, hpc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  rw [hm, EReal.coe_lt_coe_iff] at hpc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hh p _ hc)
  obtain ⟨x, y, hy, hxp, hfx, -⟩ := hf.exists_mem_subdifferential_le_add hlsc (hbot p) hlt.ne_top
    (lt_min (half_pos hδ) (sub_pos.2 hpc))
  have hxc : f x ≤ c := hfx.trans <| by
    rw [hm, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [min_le_right (δ / 2) (c - m)]
  have hdist : dist x p < δ := by
    rw [dist_eq_norm]
    exact (hxp.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  exact (hball hdist).not_ge ((hle x ⟨y, hy⟩).trans hxc)

end TauCeti
