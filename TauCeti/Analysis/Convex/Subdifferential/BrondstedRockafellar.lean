/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Eps
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Sum
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# The Brøndsted–Rockafellar theorem

The **Brøndsted–Rockafellar theorem** says that `ε`-subgradients
(`TauCeti.epsSubdifferential`) are close to subgradients: for a convex, lower semicontinuous `f`
on a real Banach space, an `ε`-subgradient `y₀` at `x₀` and `r > 0`, there are `x`
with `‖x - x₀‖ ≤ r` and a subgradient `y ∈ ∂f(x)` with `‖y - y₀‖ ≤ ε / r`. Combined with the
existence of `ε`-subgradients for positive `ε` at every point of the effective domain, this gives
the density of the points where `f` has a subgradient in the effective domain
when `f` never takes the value `⊥`.

The proof applies Ekeland's variational principle to `f - y₀`, whose `ε`-minimizer is `x₀`, with
weight `ε / r`. The resulting point `x` minimizes `f - y₀ + (ε / r) ‖· - x‖`, and the sum rule
for subdifferentials, applicable because the norm is continuous, splits `0` into a subgradient
`y` of `f` at `x` and a subgradient of `-y₀ + (ε / r) ‖· - x‖`, which forces `‖y - y₀‖ ≤ ε / r`.

## Main results

* `TauCeti.exists_mem_subdifferential_norm_sub_le`: a minimizer of `f - y₀ + c ‖· - z‖` carries a
  subgradient of `f` within `c` of `y₀`.
* `TauCeti.exists_mem_subdifferential_near`: the Brøndsted–Rockafellar theorem.
* `TauCeti.epsSubdifferential_nonempty`: existence of approximate subgradients.
* `TauCeti.setOf_ne_top_subset_closure_setOf_subdifferential_nonempty`: density of the
  subdifferential domain in the effective domain.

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

variable {E : Type*}

/-- A lower semicontinuous convex function that never takes the value `⊥` has an
`ε`-subgradient at each point of its effective domain for every positive `ε`. -/
theorem epsSubdifferential_nonempty [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) {x : E} (hx : f x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    (epsSubdifferential (topDualPairing ℝ E).flip ε f x).Nonempty := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x = a := ⟨_, (EReal.coe_toReal hx (hbot x)).symm⟩
  have ht : ((a - ε : ℝ) : EReal) < f x := by
    rw [ha, EReal.coe_lt_coe_iff]
    exact sub_lt_self _ hε
  obtain ⟨ℓ, c, hle, heq⟩ := exists_affine_le_of_lt hf hlsc hbot ht
  refine ⟨ℓ, (mem_epsSubdifferential_iff _).2 ⟨hbot x, hx, fun w ↦ le_trans ?_ (hle w)⟩⟩
  rw [ha, ← EReal.coe_add, EReal.coe_le_coe_iff, LinearMap.flip_apply, topDualPairing_apply,
    map_sub]
  linarith

section

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `z` minimizes `f - y₀ + c ‖· - z‖` for a convex `f` finite at `z` and `c ≥ 0`, then `f` has
a subgradient `y` at `z` with `‖y - y₀‖ ≤ c`. -/
theorem exists_mem_subdifferential_norm_sub_le {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {z : E} (hbot : f z ≠ ⊥) (htop : f z ≠ ⊤)
    {y₀ : StrongDual ℝ E} {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ w, f z + ((-y₀ z : ℝ) : EReal) ≤ f w + ((-y₀ w + c * ‖w - z‖ : ℝ) : EReal)) :
    ∃ y ∈ subdifferential (topDualPairing ℝ E).flip f z, ‖y - y₀‖ ≤ c := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, f z = b := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  -- `z` minimizes `f + g`, so `0 ∈ ∂(f + g)(z) = ∂f(z) + ∂g(z)`.
  set g : E → ℝ := fun w ↦ -y₀ w + c * ‖w - z‖
  have hg : ConvexOn ℝ univ g := ((-(y₀ : E →ₗ[ℝ] ℝ)).convexOn convex_univ).add
    ((convexOn_univ_norm.comp_affineMap ((AffineMap.id ℝ E) - AffineMap.const ℝ E z)).smul hc)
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

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Brøndsted–Rockafellar theorem.** Let `f` be a convex, lower semicontinuous function on
a real Banach space and let `y₀` be an `ε`-subgradient of `f` at `x₀`. For every `r > 0` there
are a point `x` with `‖x - x₀‖ ≤ r` and a subgradient `y` of `f` at `x` with `‖y - y₀‖ ≤ ε / r`.
-/
theorem exists_mem_subdifferential_near [CompleteSpace E] {f : E → EReal}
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
  obtain ⟨y, hy, hyy₀⟩ := exists_mem_subdifferential_norm_sub_le hf (hbot z) hfz
    (div_nonneg hε hr.le) fun w ↦ by
      have h := hzmin w
      rwa [add_assoc, ← EReal.coe_add, dist_eq_norm] at h
  exact ⟨z, y, hy, by rwa [← dist_eq_norm], hyy₀⟩

/-- The domain of the subdifferential of a lower semicontinuous convex function on a real
Banach space is dense in its effective domain, provided the function never takes the value `⊥`. -/
theorem setOf_ne_top_subset_closure_setOf_subdifferential_nonempty [CompleteSpace E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) :
    {x | f x ≠ ⊤} ⊆ closure {x | (subdifferential (topDualPairing ℝ E).flip f x).Nonempty} := by
  intro x hx
  obtain ⟨y, hy⟩ := epsSubdifferential_nonempty hf hlsc hbot hx zero_lt_one
  refine Metric.mem_closure_iff.2 fun r hr ↦ ?_
  obtain ⟨z, u, hu, hz, _⟩ := exists_mem_subdifferential_near hf hlsc (half_pos hr) hy
  exact ⟨z, ⟨u, hu⟩, by rw [dist_comm, dist_eq_norm]; exact hz.trans_lt (half_lt_self hr)⟩

end TauCeti
