/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# The implicit function theorem over a topological space of parameters

Let `f p : E → F` be maps between Banach spaces depending on a parameter `p` in a topological space
`P`, and let `f p₀ x₀ = 0`. If the derivatives of the maps `f p` converge to an invertible operator
as `(p, x) → (p₀, x₀)`, and `f p x` is continuous in `p`, then the zeros of `f p` near `x₀` form a
continuous graph `x = ζ p` over a neighbourhood of `p₀`
(`TauCeti.exists_continuousOn_eq_zero_iff`). The parameters may be restricted to a subset `A` of
`P`.

There is no differentiability in the parameter, and none could be asked for: a typical `P` is a
space of maps with the compact-open topology. The inverse function theorem for converging families
(`TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm`) gives the existence of the zeros
and their convergence to `x₀`; here they are moreover continuous at all parameters near `p₀`.

On a small ball around `x₀` all the maps `f p` approximate the same linear equivalence, so each has
a unique zero there (`ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`), and the distance
between the zeros for `p` and `q` is at most a constant times the value of `f q` at the zero
for `p`.

## References

* S. Lang, *Real and Functional Analysis*, 3rd edition, Springer GTM 142, 1993, Chapter XIV
  (the implicit function theorem).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
/-- A map approximating a linear equivalence `L` with a constant `c ≤ 1 / (2 C)`, where
`‖L⁻¹‖ ≤ C`, contracts distances at most by the factor `2 C`. -/
private theorem _root_.ApproximatesLinearOn.norm_sub_le_two_mul {g : E → F} {L : E ≃L[𝕜] F}
    {s : Set E} {c : ℝ≥0} (hg : ApproximatesLinearOn g (L : E →L[𝕜] F) s c) {C : ℝ}
    (hLC : ‖(L.symm : F →L[𝕜] E)‖ ≤ C) (hc : 2 * C * c ≤ 1) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖x - y‖ ≤ 2 * C * ‖g x - g y‖ := by
  have hL : ‖x - y‖ ≤ C * ‖L (x - y)‖ := by
    simpa using ((L.symm : F →L[𝕜] E).le_opNorm (L (x - y))).trans
      (mul_le_mul_of_nonneg_right hLC (norm_nonneg _))
  have h : ‖L (x - y)‖ ≤ ‖g x - g y‖ + c * ‖x - y‖ := by
    have h := norm_sub_norm_le (L (x - y)) (g x - g y)
    have h' := hg x hx y hy
    rw [norm_sub_rev] at h'
    exact sub_le_iff_le_add'.1 (h.trans h')
  nlinarith [norm_nonneg (x - y),
    mul_le_mul_of_nonneg_left h ((norm_nonneg (L.symm : F →L[𝕜] E)).trans hLC)]

/-- **The implicit function theorem over a topological space of parameters.** Let `f p : E → F` be
maps depending on a parameter `p` in a subset `A` of a topological space, with `f p₀ x₀ = 0` for
some `p₀ ∈ A`. Suppose that for `(p, x)` near `(p₀, x₀)` with `p ∈ A` the map `f p` is
differentiable at `x`, and `f q x` is continuous in `q ∈ A` at `q = p`. If the derivative of `f p`
at `x` converges to a linear equivalence as `(p, x) → (p₀, x₀)`, then near `(p₀, x₀)` the zeros of
the maps `f p` form the graph of a map `ζ`, continuous on a neighbourhood of `p₀` in `A`. -/
theorem exists_continuousOn_eq_zero_iff {f : P → E → F} {A : Set P} {p₀ : P} {x₀ : E}
    (hp₀ : p₀ ∈ A) (h₀ : f p₀ x₀ = 0)
    (hd : ∀ᶠ q : P × E in 𝓝[A] p₀ ×ˢ 𝓝 x₀, DifferentiableAt 𝕜 (f q.1) q.2)
    (hc : ∀ᶠ q : P × E in 𝓝[A] p₀ ×ˢ 𝓝 x₀, ContinuousWithinAt (fun p ↦ f p q.2) A q.1)
    {L : E ≃L[𝕜] F} (hL : Tendsto (fun q : P × E ↦ fderiv 𝕜 (f q.1) q.2) (𝓝[A] p₀ ×ˢ 𝓝 x₀)
      (𝓝 (L : E →L[𝕜] F))) :
    ∃ ζ : P → E, ∃ U ∈ 𝓝[A] p₀, ∃ O ∈ 𝓝 x₀, U ⊆ A ∧ ζ p₀ = x₀ ∧ ContinuousOn ζ U ∧
      ∀ p ∈ U, ζ p ∈ O ∧ ∀ x ∈ O, f p x = 0 ↔ x = ζ p := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  -- A constant `C` bounding the inverse of `L`, and the constant `c = 1 / (2 C)`.
  set C : ℝ≥0 := ‖(L.symm : F →L[𝕜] E)‖₊ + 1
  set c : ℝ≥0 := (2 * C)⁻¹
  have hLC : ‖(L.symm : F →L[𝕜] E)‖ ≤ C := by simp [C]
  have hcC : 2 * (C : ℝ) * c ≤ 1 := by
    simp only [c, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat]
    exact (mul_inv_cancel₀ (by positivity)).le
  -- On a ball around `x₀`, for `p` near `p₀`, the maps `f p` approximate `L` with constant `c`.
  have hclose : ∀ᶠ q : P × E in 𝓝[A] p₀ ×ˢ 𝓝 x₀,
      ‖fderiv 𝕜 (f q.1) q.2 - (L : E →L[𝕜] F)‖₊ < c := by
    have h := (hL.sub_const (L : E →L[𝕜] F)).nnNorm
    rw [sub_self, nnNorm_zero] at h
    exact h.eventually_lt_const (by positivity)
  obtain ⟨U₁, hU₁, O₁, hO₁, hUO⟩ := mem_prod_iff.1 ((hd.and hc).and hclose)
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 hO₁
  have happ {p : P} (hp : p ∈ U₁) :
      ApproximatesLinearOn (f p) (L : E →L[𝕜] F) (closedBall x₀ r) c :=
    (convex_closedBall x₀ r).approximatesLinearOn_of_nnnorm_fderiv_sub_le
      (fun x hx ↦ (hUO (mk_mem_prod hp (hrO hx))).1.1)
      fun x hx ↦ (hUO (mk_mem_prod hp (hrO hx))).2.le
  -- For `p` near `p₀` the value `f p x₀` is small, so `f p` has a unique zero in the ball.
  have hsmall : ∀ᶠ p in 𝓝[A] p₀, 2 * (C : ℝ) * ‖f p x₀‖ < r := by
    have h := ((hUO (mk_mem_prod (mem_of_mem_nhdsWithin hp₀ hU₁)
      (mem_of_mem_nhds hO₁))).1.2.norm.const_mul (2 * (C : ℝ)))
    refine h.eventually_lt_const ?_
    simpa [h₀] using hr
  have hzero (p : P) (hp : p ∈ U₁ ∧ 2 * (C : ℝ) * ‖f p x₀‖ < r) :
      ∃ a ∈ closedBall x₀ r, f p a = 0 ∧ ∀ x ∈ closedBall x₀ r, f p x = 0 → x = a := by
    obtain ⟨a, ha, haz, huniq⟩ := (happ hp.1).exists_eq_zero_of_two_mul_norm_le hLC hcC hp.2.le
    exact ⟨a, closedBall_subset_closedBall hp.2.le ha, haz, huniq⟩
  choose! ζ hζb hζz hζu using hzero
  have hU := inter_mem (inter_mem hU₁ hsmall) self_mem_nhdsWithin
  have hp₀U := mem_of_mem_nhdsWithin hp₀ hU
  refine ⟨ζ, _, hU, closedBall x₀ r, closedBall_mem_nhds x₀ hr, inter_subset_right,
    (hζu p₀ hp₀U.1 x₀ (mem_closedBall_self hr.le) h₀).symm, fun p hp ↦ ?_,
    fun p hp ↦ ⟨hζb p hp.1, fun x hx ↦ ⟨hζu p hp.1 x hx, fun h ↦ h ▸ hζz p hp.1⟩⟩⟩
  -- The distance from the zero for `q` to that for `p` is at most `2 C ‖f q (ζ p)‖`.
  have hcont : Tendsto (fun q ↦ 2 * (C : ℝ) * ‖f q (ζ p)‖) (𝓝[A] p) (𝓝 0) := by
    have h := (hUO (mk_mem_prod hp.1.1 (hrO (hζb p hp.1)))).1.2.norm.const_mul (2 * (C : ℝ))
    simpa [ContinuousWithinAt, hζz p hp.1] using h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_
    (hcont.mono_left (nhdsWithin_mono p inter_subset_right)))
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h := (happ hq.1.1).norm_sub_le_two_mul hLC hcC (hζb q hq.1) (hζb p hp.1)
  rw [hζz q hq.1, zero_sub, norm_neg] at h
  simpa using h

end TauCeti
