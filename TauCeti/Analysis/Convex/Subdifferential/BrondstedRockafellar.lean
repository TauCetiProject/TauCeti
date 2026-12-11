/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.Normed.Module.Dual
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential.Sum
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# The `ε`-subdifferential and the Brøndsted–Rockafellar theorem

Let `E` and `F` be real vector spaces paired by `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` and let `f : E → EReal`.
For `ε ≥ 0`, a point `y : F` is an *`ε`-subgradient* of `f` at `x` when `f x` is finite and
`f x + B (x' - x) y - ε ≤ f x'` for every `x'`; these form the *`ε`-subdifferential*
`epsSubdifferential B ε f x`. At `ε = 0` it is the subdifferential, and it grows with `ε`.

The **Brøndsted–Rockafellar theorem** says that `ε`-subgradients are close to subgradients: for a
convex, lower semicontinuous `f` on a real Banach space, never `⊥`, an `ε`-subgradient `y₀` at `x₀`
and `r > 0`, there are `x` with `‖x - x₀‖ ≤ r` and a subgradient `y ∈ ∂f(x)` with
`‖y - y₀‖ ≤ ε / r`. In particular the points where `f` has a subgradient are dense in the
effective domain of `f`.

The proof applies Ekeland's variational principle to `f - y₀`, whose `ε`-minimizer is `x₀`, with
weight `ε / r`. The resulting point `x` minimizes `f - y₀ + (ε / r) ‖· - x‖`, and the sum rule
for subdifferentials, applicable because the norm is continuous, splits `0` into a subgradient
`y` of `f` at `x` and a subgradient of `-y₀ + (ε / r) ‖· - x‖`, which forces `‖y - y₀‖ ≤ ε / r`.

## Main definitions

* `TauCeti.epsSubdifferential B ε f x`: the `ε`-subdifferential of `f` at `x`.

## Main results

* `TauCeti.epsSubdifferential_zero`: the `0`-subdifferential is the subdifferential.
* `TauCeti.epsSubdifferential_mono`: the `ε`-subdifferential grows with `ε`.
* `TauCeti.exists_mem_subdifferential_near`: the Brøndsted–Rockafellar theorem.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren der mathematischen Wissenschaften 306, Springer, 1993, Chapter XI, Definition 1.1.1,
  p. 92.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Encyclopedia of Mathematics and its Applications 109, Cambridge University
  Press, 2010, Theorem 4.3.2, p. 162.
* A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex functions*,
  Proc. Amer. Math. Soc. 16 (1965), 605–611.
-/

public section

open Set

namespace TauCeti

section Pairing

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The `ε`-subdifferential of `f : E → EReal` at `x` with respect to the pairing `B`: the set
of `y : F` such that `f x` is finite and `f x + B (x' - x) y - ε ≤ f x'` for every `x'`. -/
def epsSubdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (ε : ℝ) (f : E → EReal) (x : E) : Set F :=
  {y | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x'}

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {ε ε' : ℝ} {f : E → EReal} {x : E} {y : F}

/-- The defining condition for an `ε`-subgradient. -/
@[simp]
theorem mem_epsSubdifferential_iff :
    y ∈ epsSubdifferential B ε f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x' :=
  Iff.rfl

/-- The `0`-subdifferential is the subdifferential. -/
@[simp]
theorem epsSubdifferential_zero : epsSubdifferential B 0 f x = subdifferential B f x := by
  ext y
  simp

/-- The `ε`-subdifferential grows with `ε`. -/
theorem epsSubdifferential_mono (h : ε ≤ ε') :
    epsSubdifferential B ε f x ⊆ epsSubdifferential B ε' f x := fun _ hy ↦
  ⟨hy.1, hy.2.1, fun x' ↦ (add_le_add_right (EReal.coe_le_coe_iff.2 (by linarith)) _).trans
    (hy.2.2 x')⟩

/-- For `ε ≥ 0`, every subgradient is an `ε`-subgradient. -/
theorem subdifferential_subset_epsSubdifferential (h : 0 ≤ ε) :
    subdifferential B f x ⊆ epsSubdifferential B ε f x :=
  epsSubdifferential_zero B (f := f) (x := x) ▸ epsSubdifferential_mono B h

end Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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
  simp only [g, mul_zero, add_zero, add_sub_cancel_left, sub_sub_cancel_left, norm_neg,
    LinearMap.flip_apply, topDualPairing_apply, map_add, map_sub, map_neg, sub_self, norm_zero,
    LinearMap.neg_apply, neg_neg] at h₁ h₂
  rw [sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **The Brøndsted–Rockafellar theorem.** Let `f` be a convex, lower semicontinuous function on
a real Banach space, never `⊥`, and let `y₀` be an `ε`-subgradient of `f` at `x₀`, with `ε > 0`.
For every `r > 0` there are a point `x` with `‖x - x₀‖ ≤ r` and a subgradient `y` of `f` at `x`
with `‖y - y₀‖ ≤ ε / r`. -/
theorem exists_mem_subdifferential_near [CompleteSpace E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hlsc : LowerSemicontinuous f) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ : E}
    {y₀ : StrongDual ℝ E} (hy₀ : y₀ ∈ epsSubdifferential (topDualPairing ℝ E).flip ε f x₀) :
    ∃ x : E, ∃ y : StrongDual ℝ E, y ∈ subdifferential (topDualPairing ℝ E).flip f x ∧
      ‖x - x₀‖ ≤ r ∧ ‖y - y₀‖ ≤ ε / r := by
  obtain ⟨hx₀bot, hx₀top, hy₀⟩ := hy₀
  -- `x₀` is an `ε`-minimizer of `φ = f - y₀`.
  set φ : E → EReal := fun x ↦ f x + ((-y₀ x : ℝ) : EReal)
  have hφ : LowerSemicontinuous φ :=
    hlsc.add' (continuous_coe_real_ereal.comp y₀.continuous.neg).lowerSemicontinuous
      fun x ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x₀ = a := ⟨_, (EReal.coe_toReal hx₀top hx₀bot).symm⟩
  have hmin (x : E) : φ x₀ ≤ φ x + ε := by
    rcases eq_or_ne (f x) ⊤ with hx | hx
    · simp [φ, hx]
    obtain ⟨b, hb⟩ : ∃ b : ℝ, f x = b := ⟨_, (EReal.coe_toReal hx (hbot x)).symm⟩
    have h := hy₀ x
    rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    simp only [φ, ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff]
    change a + (y₀ (x - x₀) - ε) ≤ b at h
    rw [map_sub] at h
    linarith
  have hφbot (x : E) : φ x ≠ ⊥ := by
    rw [Ne, EReal.add_eq_bot_iff, not_or]
    exact ⟨hbot x, EReal.coe_ne_bot _⟩
  have hφx₀ : φ x₀ ≠ ⊤ := by
    simp only [φ, ha, ← EReal.coe_add, ne_eq, EReal.coe_ne_top, not_false_eq_true]
  obtain ⟨z, hzd, hzφ, hzmin⟩ := hφ.exists_dist_le_and_le_add_mul_dist hφbot hφx₀ hε hr hmin
  have hfz : f z ≠ ⊤ := fun h ↦ hφx₀ (top_le_iff.1 (by simpa [φ, h] using hzφ))
  obtain ⟨y, hy, hyy₀⟩ := exists_mem_subdifferential_norm_sub_le hf (hbot z) hfz
    (div_pos hε hr).le fun w ↦ by
      have h := hzmin w
      rwa [add_assoc, ← EReal.coe_add, dist_eq_norm] at h
  exact ⟨z, y, hy, by rwa [← dist_eq_norm], hyy₀⟩

end TauCeti
