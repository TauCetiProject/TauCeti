/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Continuity
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.IteratedDeriv.Indicator
import TauCeti.Analysis.Holder.Interpolation.Segment

/-!
# An interpolation criterion for weakly parameter-dependent symbols

A weakly parameter-dependent symbol `a(x, ξ, r)` of frequency order `m` and anisotropy `d`
(`TauCeti.WeakParameterSymbol`) satisfies one family of estimates for every parameter derivative
`∂_r^j a`. This file shows that it is enough to approximate a family of functions `σ(r)` itself by
such symbols, to every order in the frequency, provided that every derivative of `σ(r)` in all
variables grows at most polynomially in the frequency, uniformly in the parameter
(`TauCeti.exists_weakParameterSymbol_of_forall_exists_norm_sub_le`). The approximating symbols may
depend on the order, on the derivative in `(x, ξ)` and on the compact set of positions, and nothing
is assumed about the parameter derivatives of the differences.

This is the parametric form of the criterion by which a smooth function with an asymptotic
expansion and derivatives of polynomial growth is a symbol. It applies to families of operators,
such as resolvents, whose differences from explicit parametrices are controlled only through
bounds uniform in the parameter.

## The argument

Let `g(r) = ∂_x^α ∂_ξ^β (σ(r) - b(r))(x, ξ)` for an approximating symbol `b`. The function `g` is
`O(⟨ξ⟩^{-2N'})` for an arbitrary `N'`, and its parameter derivatives of order `j` are
`O(⟨ξ⟩^{2 L_j})` with an exponent `L_j` that does not depend on `N'`. Interpolating the first
derivative between the function and its second derivative along a segment of parameters of length
comparable to `⟨ξ⟩^{-2(N + L)}`
(`TauCeti.norm_deriv_le_of_segment`) shows, one parameter derivative at a time, that all
`∂_r^j g` decay to any prescribed order. The set of parameters only has to contain, at each of its
points, a segment of a fixed length.

## Main results

* `TauCeti.exists_weakParameterSymbol_of_forall_exists_norm_sub_le`: the interpolation criterion.

Sectors and truncated sectors contain segments of a fixed length from each of their points
(`TauCeti.exists_forall_add_mul_mem_of_forall_mul_mem`,
`TauCeti.exists_forall_add_mul_mem_inter_ball`). The parameter derivatives of the approximating
symbols commute with their derivatives in `(x, ξ)`
(`TauCeti.WeakParameterSymbol.hasDerivAt_mixedDeriv_iteratedDeriv_coefficient`).

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer,
  Proposition 18.1.4 (the criterion without a parameter).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff

namespace TauCeti

variable {n : ℕ} {R : Opens ℂ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {d m : ℝ}
  {σ : ℕ → ℂ → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}

/-- The arithmetic of the interpolation step: with a function of size `C w ^ (-(2 N + L))`, a second
derivative of size `B w ^ L` and the step `h = (δ / 2) w ^ (-(N + L))`, both terms of the
interpolation inequality are multiples of `w ^ (-N)`. -/
private theorem interpolation_bound_eq {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (B C L N : ℝ) :
    2 * (C * w ^ (-(2 * N + L))) / (δ / 2 * w ^ (-(N + L))) +
        B * w ^ L * (δ / 2 * w ^ (-(N + L))) =
      (4 * C / δ + B * (δ / 2)) * w ^ (-N) := by
  have h₁ : w ^ (-(2 * N + L)) = w ^ (-N) * w ^ (-(N + L)) := by
    rw [← Real.rpow_add hw]; ring_nf
  have h₂ : w ^ L * w ^ (-(N + L)) = w ^ (-N) := by
    rw [← Real.rpow_add hw]; ring_nf
  have h₃ : w ^ (-(N + L)) ≠ 0 := by positivity
  rw [h₁, ← h₂]
  field_simp
  ring

/-- The interpolation step for one derivative `∂_x^α ∂_ξ^β` and one compact set `K` of positions:
if `σ 0` is approximated to every order by weakly parameter-dependent symbols, and the parameter
derivatives `σ j` of `σ 0` have polynomial growth, then every `σ j` is approximated to every order
by the `j`-th parameter derivatives of such symbols. -/
private theorem exists_norm_sub_iteratedDeriv_le {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ r ∈ R, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ R)
    {α β : List (Fin n)} {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hderiv : ∀ j x ξ, ∀ r ∈ R, HasDerivAt (fun r ↦ mixedDeriv α β (σ j r) x ξ)
      (mixedDeriv α β (σ (j + 1) r) x ξ) r)
    (hcrude : ∀ j, ∃ ℓ C : ℝ, ∀ r ∈ R, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (σ j r) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ℓ)
    (happrox : ∀ N : ℝ, ∃ (b : WeakParameterSymbol n R V W d m) (C : ℝ), ∀ r ∈ R, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (σ 0 r) x ξ - mixedDeriv α β (b.coefficient · r) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (-N)) (j : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    ∃ (b : WeakParameterSymbol n R V W d m) (C : ℝ), 0 ≤ C ∧ ∀ r ∈ R, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (σ j r) x ξ -
        mixedDeriv α β (fun p ↦ iteratedDeriv j (b.coefficient p) r) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (-N) := by
  induction j generalizing N with
  | zero =>
    obtain ⟨b, C, hC⟩ := happrox N
    refine ⟨b, |C|, abs_nonneg C, fun r hr x hx ξ ↦ ?_⟩
    simp only [iteratedDeriv_zero]
    exact (hC r hr x hx ξ).trans (by gcongr; exact le_abs_self C)
  | succ j ih =>
    obtain ⟨ℓ, C₂, hC₂⟩ := hcrude (j + 1 + 1)
    set e : ℝ := (m + d * (j + 1 + 1 : ℕ) - β.length) / 2
    set L : ℝ := max ℓ (max e 0)
    have hL : 0 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨b, C, hC0, hC⟩ := ih (N := 2 * N + L) (by positivity)
    obtain ⟨C₃, hC₃0, hC₃⟩ := b.exists_bound K hK (j + 1 + 1) α β
    refine ⟨b, 4 * C / δ + (|C₂| + C₃) * (δ / 2), by positivity, fun r hr x hx ξ ↦ ?_⟩
    obtain ⟨v, hv, hseg⟩ := hR r hr
    set w : ℝ := 1 + ‖ξ‖ ^ 2
    have hw : 1 ≤ w := by simp only [w]; linarith [sq_nonneg ‖ξ‖]
    have hw0 : 0 < w := by linarith
    -- The step balancing the decay of the difference against the growth of its second derivative.
    have hstep : w ^ (-(N + L)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith)
    have key := norm_deriv_le_of_segment
      (f := fun z ↦ mixedDeriv α β (σ j z) x ξ -
        mixedDeriv α β (fun p ↦ iteratedDeriv j (b.coefficient p) z) x ξ)
      (f' := fun z ↦ mixedDeriv α β (σ (j + 1) z) x ξ -
        mixedDeriv α β (fun p ↦ iteratedDeriv (j + 1) (b.coefficient p) z) x ξ)
      (f'' := fun z ↦ mixedDeriv α β (σ (j + 1 + 1) z) x ξ -
        mixedDeriv α β (fun p ↦ iteratedDeriv (j + 1 + 1) (b.coefficient p) z) x ξ)
      (r := r) (v := v) hv (δ := δ) (A := C * w ^ (-(2 * N + L))) (B := (|C₂| + C₃) * w ^ L)
      (h := δ / 2 * w ^ (-(N + L)))
      (fun t ht ↦ (hderiv j x ξ _ (hseg t ht)).sub
        (b.hasDerivAt_mixedDeriv_iteratedDeriv_coefficient j α β x ξ (hseg t ht)))
      (fun t ht ↦ (hderiv (j + 1) x ξ _ (hseg t ht)).sub
        (b.hasDerivAt_mixedDeriv_iteratedDeriv_coefficient (j + 1) α β x ξ (hseg t ht)))
      (fun t ht ↦ hC _ (hseg t ht) x hx ξ)
      (fun t ht ↦ ?_) (by positivity) (by nlinarith)
    · exact key.trans_eq (interpolation_bound_eq hw0 hδ _ C L N)
    · refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      gcongr
      · refine (hC₂ _ (hseg t ht) x hx ξ).trans ?_
        gcongr
        · exact le_abs_self _
        · exact le_max_left _ _
      · refine (hC₃ x hx ξ _ (hseg t ht)).trans ?_
        gcongr
        exact (le_max_left _ _).trans (le_max_right _ _)

/-- **The interpolation criterion for weakly parameter-dependent symbols.** Let `R` be an open set
of parameters which contains, at each of its points, a segment of a fixed length `δ > 0`. Let `σ j`
be the successive parameter derivatives of a family `σ 0` of smooth functions of `(x, ξ)`. Suppose
that, uniformly in `r ∈ R` and for `x` in compact sets,

* every derivative `∂_x^α ∂_ξ^β σ j r` has at most polynomial growth in the frequency, and
* for every `N` there is a weakly parameter-dependent symbol `b` of frequency order `m` and
  anisotropy `d` with `∂_x^α ∂_ξ^β (σ 0 r - b(·, ·, r)) = O((1 + ‖ξ‖²)^{-N})`.

Then `σ 0` is a weakly parameter-dependent symbol of frequency order `m` and anisotropy `d`. -/
theorem exists_weakParameterSymbol_of_forall_exists_norm_sub_le {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ r ∈ R, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ R)
    (hσ : ∀ j, ∀ r ∈ R, ContDiff ℝ ∞ (σ j r))
    (hderiv : ∀ j α β x ξ, ∀ r ∈ R, HasDerivAt (fun r ↦ mixedDeriv α β (σ j r) x ξ)
      (mixedDeriv α β (σ (j + 1) r) x ξ) r)
    (hcrude : ∀ j α β, ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ ℓ C : ℝ,
      ∀ r ∈ R, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (σ j r) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ℓ)
    (happrox : ∀ α β, ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ N : ℝ,
      ∃ (b : WeakParameterSymbol n R V W d m) (C : ℝ), ∀ r ∈ R, ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β (σ 0 r) x ξ - mixedDeriv α β (b.coefficient · r) x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ (-N)) :
    ∃ a : WeakParameterSymbol n R V W d m, ∀ r ∈ R, ∀ p, a.coefficient p r = σ 0 r p := by
  have hd (j : ℕ) (p : CoordinateSpace n × CoordinateSpace n) {r : ℂ} (hr : r ∈ R) :
      HasDerivAt (fun r ↦ σ j r p) (σ (j + 1) r p) r := by
    simpa using hderiv j [] [] p.1 p.2 r hr
  have hit (j : ℕ) (p : CoordinateSpace n × CoordinateSpace n) : ∀ r ∈ R,
      iteratedDeriv j ((R : Set ℂ).indicator fun r ↦ σ 0 r p) r = σ j r p := by
    intro r hr
    rw [iteratedDeriv_indicator_of_mem R.isOpen hr]
    induction j generalizing r with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ← (hd j p hr).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [R.isOpen.mem_nhds hr] with z hz using ih z hz
  refine ⟨{
    coefficient := fun p ↦ (R : Set ℂ).indicator fun r ↦ σ 0 r p
    contDiffOn_coefficient := fun p ↦ DifferentiableOn.contDiffOn (fun r hr ↦
      ((hd 0 p hr).differentiableAt.differentiableWithinAt).congr
        (fun z hz ↦ indicator_of_mem hz _) (indicator_of_mem hr _)) R.isOpen
    coefficient_of_notMem := fun p r hr ↦ indicator_of_notMem hr _
    contDiff_iteratedDeriv := fun j r hr ↦ by simpa only [hit j _ r hr] using hσ j r hr
    exists_bound := fun K hK j α β ↦ ?_ }, fun r hr p ↦
      indicator_of_mem (s := (R : Set ℂ)) hr fun r ↦ σ 0 r p⟩
  set e : ℝ := (m + d * j - β.length) / 2
  obtain ⟨b, C, hC0, hC⟩ := exists_norm_sub_iteratedDeriv_le hδ hR hK (hderiv · α β)
    (hcrude · α β K hK) (happrox α β K hK) j (le_max_left 0 (-e))
  obtain ⟨C₁, hC₁0, hC₁⟩ := b.exists_bound K hK j α β
  refine ⟨C + C₁, by positivity, fun x hx ξ r hr ↦ ?_⟩
  simp only [hit j _ r hr]
  have hw : 1 ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖ξ‖)
  calc ‖mixedDeriv α β (σ j r) x ξ‖
      ≤ ‖mixedDeriv α β (σ j r) x ξ -
          mixedDeriv α β (fun p ↦ iteratedDeriv j (b.coefficient p) r) x ξ‖ +
        ‖mixedDeriv α β (fun p ↦ iteratedDeriv j (b.coefficient p) r) x ξ‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ e + C₁ * (1 + ‖ξ‖ ^ 2) ^ e := by
        refine add_le_add ((hC r hr x hx ξ).trans ?_) (hC₁ x hx ξ r hr)
        gcongr
        linarith [le_max_right 0 (-e)]
    _ = _ := by ring

end TauCeti
