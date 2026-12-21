/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Local minima of the maximum of two functions

At a right local minimum of the maximum of two right-differentiable real-valued functions,
the maximum of the two right derivatives is nonnegative. On a real topological vector space,
the same holds for directional and Fréchet derivatives. Consequently, at a local minimum of the
maximum of two functions whose Fréchet derivatives are represented via an anisotropic bilinear
form (neither symmetry nor positive definiteness is needed, and only the second slot needs to
be continuous), equal self-pairings force the representing vectors to be opposite. The maximum
need not be differentiable, and no norm or finite-dimensionality assumption is needed.

## Main results

* `IsMinFilter.max_hasDerivWithinAt_nonneg`: the maximum of two right derivatives is nonnegative.
* `IsLocalMin.max_hasLineDerivAt_nonneg`: the maximum of two directional derivatives is nonnegative.
* `IsLocalMin.max_hasFDerivAt_nonneg`: the corresponding Fréchet derivative consequence.
* `IsLocalMin.eq_neg_of_max_hasFDerivAt_bilin`: equal self-pairings for an anisotropic bilinear
  form force opposite representing vectors.
* `IsLocalMin.eq_neg_of_max_hasGradientAt`: the inner-product gradient formulation.

Applied to two local inverse exponential radius branches at a first minimal collision, the
bilinear result gives the opposite terminal velocities in Klingenberg's lemma.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture* (2007), Theorem 1.36.
* Related public formalizations:
  [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
  [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter
open scoped Topology

/-- At a right local minimum of the maximum of two functions, the maximum of their right
derivatives is nonnegative. -/
theorem IsMinFilter.max_hasDerivWithinAt_nonneg {f g : ℝ → ℝ} {a b x : ℝ}
    (hmin : IsMinFilter (fun t ↦ Max.max (f t) (g t)) (𝓝[>] x) x)
    (hf : HasDerivWithinAt f a (Ioi x) x) (hg : HasDerivWithinAt g b (Ioi x) x) :
    0 ≤ Max.max a b := by
  by_contra hneg
  obtain ⟨ha, hb⟩ := max_lt_iff.mp (lt_of_not_ge hneg)
  obtain ⟨_, hft, hgt, hmt⟩ :=
    ((hf.eventually_lt_of_neg ha).and ((hg.eventually_lt_of_neg hb).and hmin)).exists
  grind

/-- At a local minimum of the maximum of two functions, the maximum of their line derivatives
in any direction is nonnegative. -/
theorem IsLocalMin.max_hasLineDerivAt_nonneg
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E]
    {f g : E → ℝ} {a b : ℝ} {x y : E}
    (hmin : IsLocalMin (fun z ↦ Max.max (f z) (g z)) x)
    (hf : HasLineDerivAt ℝ f a x y) (hg : HasLineDerivAt ℝ g b x y) :
    0 ≤ Max.max a b := by
  have hm : IsLocalMin (fun t : ℝ ↦ Max.max (f (x + t • y)) (g (x + t • y))) 0 :=
    IsLocalMin.comp_continuous (f := fun z ↦ Max.max (f z) (g z))
      (g := fun t : ℝ ↦ x + t • y) (by simpa using hmin) (by fun_prop)
  exact (hm.filter_mono nhdsWithin_le_nhds).max_hasDerivWithinAt_nonneg
    hf.hasDerivWithinAt hg.hasDerivWithinAt

/-- At a local minimum of the maximum of two functions on a real topological vector space,
the maximum of their Fréchet derivatives is nonnegative in every direction. -/
theorem IsLocalMin.max_hasFDerivAt_nonneg
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hmin : IsLocalMin (fun z ↦ Max.max (f z) (g z)) x)
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (y : E) :
    0 ≤ Max.max (f' y) (g' y) :=
  hmin.max_hasLineDerivAt_nonneg (hf.hasLineDerivAt' y) (hg.hasLineDerivAt' y)

/-- At a local minimum of the maximum of two functions on a real topological vector space whose
Fréchet derivatives are represented via an anisotropic bilinear form `B` (`B w w ≠ 0` for
`w ≠ 0`), equal self-pairings `B u u = B v v` force `u = -v`. Neither symmetry nor positive
definiteness of `B` is needed, and only the second slot needs to be continuous. -/
theorem IsLocalMin.eq_neg_of_max_hasFDerivAt_bilin
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {f g : E → ℝ} {x u v : E}
    (hmin : IsLocalMin (fun y ↦ Max.max (f y) (g y)) x)
    (B : E →ₗ[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ w, w ≠ 0 → B w w ≠ 0)
    (hf : HasFDerivAt f (B u) x) (hg : HasFDerivAt g (B v) x)
    (hnorm : B u u = B v v) : u = -v := by
  have hmax : ∀ y, 0 ≤ Max.max (B u y) (B v y) := hmin.max_hasFDerivAt_nonneg hf hg
  rcases eq_or_ne u 0 with rfl | hu
  · have hv : v = 0 := by_contra fun hv ↦ hB v hv (by simpa using hnorm.symm)
    simp [hv]
  have huu : B u u ≠ 0 := hB u hu
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : E, B u u₀ < 0 :=
    (lt_or_gt_of_ne huu).elim (⟨u, ·⟩) fun h ↦ ⟨-u, by simpa using h⟩
  -- Every vector in `ker (B u)` lies in `ker (B v)`, otherwise `u₀ + t • y` makes both
  -- derivatives negative.
  have hker : LinearMap.ker (B u).toLinearMap ≤ LinearMap.ker (B v).toLinearMap := by
    intro y huy
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at huy ⊢
    by_contra hvy
    let t : ℝ := -(B v u₀ + 1) / B v y
    have h1 : B u (u₀ + t • y) < 0 := by simp [huy, hu₀]
    have h2 : B v (u₀ + t • y) < 0 := by
      simp only [map_add, map_smul, smul_eq_mul, t, div_mul_cancel₀ _ hvy]
      linarith
    exact not_lt_of_ge (hmax (u₀ + t • y)) (max_lt h1 h2)
  obtain ⟨c, hcBv⟩ := Submodule.mem_span_singleton.mp
    (Module.Dual.mem_span_singleton_of_ker_le_ker hker)
  have hBv : B v = c • B u := by
    ext w
    simpa using (LinearMap.congr_fun hcBv w).symm
  have hc_nonpos : c ≤ 0 := by
    have hvu₀ : 0 ≤ c * B u u₀ := by
      have := hmax u₀
      simp only [hBv, smul_apply, smul_eq_mul] at this
      grind
    nlinarith
  have hvu : v = c • u := by_contra fun hne ↦ hB (v - c • u) (sub_ne_zero.mpr hne) (by simp [hBv])
  have h1 : B u u = c ^ 2 * B u u := by
    calc B u u = B v v := hnorm
      _ = B (c • u) (c • u) := by rw [hvu]
      _ = c ^ 2 * B u u := by simp [sq, mul_assoc]
  have hc_sq : c ^ 2 = 1 := mul_right_cancel₀ huu (by linarith)
  have hc : c = -1 := by nlinarith
  simp [hvu, hc]

/-- Equal-norm inner-product gradients are opposite at a local minimum of the maximum. -/
theorem IsLocalMin.eq_neg_of_max_hasGradientAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f g : E → ℝ} {x u v : E}
    (hmin : IsLocalMin (fun y ↦ Max.max (f y) (g y)) x)
    (hf : HasGradientAt f u x) (hg : HasGradientAt g v x)
    (hnorm : ‖u‖ = ‖v‖) : u = -v :=
  hmin.eq_neg_of_max_hasFDerivAt_bilin (InnerProductSpace.toDual ℝ E).toLinearMap
    (fun _ ha ↦ (real_inner_self_pos.mpr ha).ne') hf.hasFDerivAt hg.hasFDerivAt
    (by simp [hnorm])
