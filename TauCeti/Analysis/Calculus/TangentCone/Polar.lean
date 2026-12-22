/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Functionals nonpositive on the tangent cone

Let `S` be a set in a finite-dimensional real normed space `E` and `x` a point. A continuous
linear functional `φ` that is nonpositive on the tangent cone `posTangentConeAt S x` is, along `S`,
nonpositive up to a term of order `o(‖y - x‖)`: for every `ε > 0`, eventually
`φ (y - x) ≤ ε * ‖y - x‖` for `y ∈ S` near `x`. The proof normalizes a sequence violating the bound
and extracts a limit on the unit sphere, which is compact; the limit is a tangent direction on
which `φ` is positive.

Consequently such a `φ` is the negated derivative at `x` of a function minimized on `S` at `x`,
namely `y ↦ -φ (y - x) + max (φ (y - x)) 0` on `S` and `y ↦ -φ (y - x)` off `S`. Conversely, the
negated derivative of a function with a local minimum on `S` at `x` is nonpositive on the tangent
cone (Mathlib's `IsLocalMinOn.hasFDerivWithinAt_nonneg`). So the polar of the tangent cone consists
exactly of the negated derivatives of the functions minimized on `S` at `x`. This is the step of the
Gould–Tolle theorem of nonlinear programming that produces, from a functional nonpositive on the
tangent cone of a feasible set, an objective with a local minimum there.

The point `x` need not lie in `S`.

## Main statements

* `TauCeti.eventually_apply_sub_le_mul_norm_sub_of_posTangentConeAt`: a functional nonpositive on
  the tangent cone is at most `ε * ‖y - x‖` at the points `y ∈ S` near `x`.
* `TauCeti.exists_hasFDerivAt_neg_isMinOn_iff`: `φ` is nonpositive on the tangent cone if and only
  if `-φ` is the derivative at `x` of a function minimized on `S` at `x`.

## References

* F. J. Gould and J. W. Tolle, *A necessary and sufficient qualification for constrained
  optimization*, SIAM J. Appl. Math. 20 (1971), 164–172.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Theorem 6.11.
* D. P. Bertsekas and A. E. Ozdaglar, *Pseudonormality and a Lagrange multiplier theory for
  constrained optimization*, J. Optim. Theory Appl. 114 (2002), 287–343, pp. 292–293.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {x : E} {φ : StrongDual ℝ E}

/-- A continuous linear functional nonpositive on the tangent cone of `S` at `x` is at most
`ε * ‖y - x‖` at the points `y ∈ S` near `x`, for every `ε > 0`. -/
theorem eventually_apply_sub_le_mul_norm_sub_of_posTangentConeAt
    (hφ : ∀ d ∈ posTangentConeAt S x, φ d ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[S] x, φ (y - x) ≤ ε * ‖y - x‖ := by
  by_contra hne
  obtain ⟨y, hyl, hy⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
  simp only [not_le] at hy
  have hyx (n : ℕ) : y n - x ≠ 0 := fun h0 ↦ by simpa [h0] using hy n
  -- The normalized differences lie on the unit sphere, so a subsequence converges to some `v`.
  have hu (n : ℕ) : ‖y n - x‖⁻¹ • (y n - x) ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hyx n]
  obtain ⟨v, -, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu
  have hyψ : Tendsto (y ∘ ψ) atTop (𝓝[S] x) := hyl.comp hψ.tendsto_atTop
  -- The limit `v` is a tangent direction ...
  have hv : v ∈ posTangentConeAt S x := by
    refine mem_tangentConeAt_of_seq atTop (fun n ↦ ‖y (ψ n) - x‖₊⁻¹) (fun n ↦ y (ψ n) - x)
      ?_ ?_ ?_
    · simpa using (tendsto_nhds_of_tendsto_nhdsWithin hyψ).sub_const x
    · filter_upwards [tendsto_nhdsWithin_iff.1 hyψ |>.2] with n hn
      simpa using hn
    · simpa [NNReal.smul_def, Function.comp_def] using hlim
  -- ... on which `φ` is at least `ε`, because it exceeds `ε` along the sequence.
  have hεv : ε ≤ φ v := by
    refine ge_of_tendsto ((φ.continuous.tendsto v).comp hlim) (Eventually.of_forall fun n ↦ ?_)
    have hpos : 0 < ‖y (ψ n) - x‖ := norm_pos_iff.2 (hyx (ψ n))
    have := hy (ψ n)
    simp only [Function.comp_apply, map_smul, smul_eq_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith
  linarith [hφ v hv]

/-- **Functionals nonpositive on the tangent cone are negated derivatives of functions minimized
on the set.** A continuous linear functional `φ` is nonpositive on the tangent cone of `S` at `x`
if and only if some function `f` with derivative `-φ` at `x` attains its minimum on `S` at `x`. -/
theorem exists_hasFDerivAt_neg_isMinOn_iff :
    (∃ f : E → ℝ, HasFDerivAt f (-φ) x ∧ IsMinOn f S x) ↔
      ∀ d ∈ posTangentConeAt S x, φ d ≤ 0 := by
  refine ⟨fun ⟨f, hf, hmin⟩ d hd ↦ ?_, fun hφ ↦ ?_⟩
  · simpa using hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt hd
  -- Correct `-φ (y - x)` by its positive part on `S`; the correction is `o(‖y - x‖)`.
  have hx : S.indicator (fun y ↦ max (φ (y - x)) 0) x = 0 :=
    indicator_apply_eq_zero.2 fun _ ↦ by simp
  refine ⟨fun y ↦ -φ (y - x) + S.indicator (fun y ↦ max (φ (y - x)) 0) y, ?_,
    isMinOn_iff.2 fun y hy ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hS := eventually_apply_sub_le_mul_norm_sub_of_posTangentConeAt hφ hε
    rw [eventually_nhdsWithin_iff] at hS
    have hS0 : ∀ᶠ k in 𝓝 (0 : E), x + k ∈ S → φ k ≤ ε * ‖k‖ := by
      have := (continuous_const_add x).tendsto' 0 x (add_zero x)
      filter_upwards [this.eventually hS] with k hk hkS
      simpa using hk hkS
    filter_upwards [hS0] with k hk
    have hεk : 0 ≤ ε * ‖k‖ := by positivity
    by_cases hkS : x + k ∈ S
    · have hmax : |max (φ k) 0| ≤ ε * ‖k‖ := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (hk hkS) hεk
      simp only [add_sub_cancel_left, indicator_of_mem hkS, hx, sub_self, map_zero, neg_zero,
        add_zero, sub_zero, neg_apply, sub_neg_eq_add, Real.norm_eq_abs]
      rwa [add_comm (-φ k), neg_add_cancel_right]
    · simpa [-map_sub, hx, indicator_of_notMem hkS] using hεk
  · simp only [sub_self, map_zero, neg_zero, hx, add_zero, indicator_of_mem hy]
    linarith [le_max_left (φ (y - x)) 0]

end TauCeti
