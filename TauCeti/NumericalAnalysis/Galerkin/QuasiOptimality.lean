/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Quasi-optimality of Galerkin approximations

Let `A : V →L[𝕜] StrongDual 𝕜 W` be a bounded bilinear form, `A v w = a(v, w)`, with exact
solution `A u = ℓ`, and let `u_h` in a trial subspace `X ≤ V` solve the discrete problem
`a(u_h, w) = ℓ(w)` for `w` in a test subspace `Y ≤ W`. The error `u - u_h` then satisfies
*Galerkin orthogonality*, `a(u - u_h, w) = 0` for `w ∈ Y`. Quasi-optimality bounds the error by
a constant times the best approximation error `Metric.infDist u X`, the distance from `u` to the
trial space.

## Main results

* `ContinuousLinearMap.galerkin_orthogonality`: the error is orthogonal to the test space.
* `ContinuousLinearMap.norm_sub_le_of_infSup`: **Babuška's bound**. Under the discrete inf-sup
  condition with constant `α > 0`, `‖u - u_h‖ ≤ (1 + ‖A‖ / α) * infDist u X`.
* `ContinuousLinearMap.tendsto_of_infSup`: Galerkin approximations on subspaces with discrete
  inf-sup constants bounded below converge whenever the best approximation errors tend to zero.
* `ContinuousLinearMap.norm_sub_le_of_coercive`: **Céa's lemma**. For a coercive real form
  `α ‖v‖ ^ 2 ≤ B v v` and `Y = X`, `‖u - u_h‖ ≤ ‖B‖ / α * infDist u X`.
* `ContinuousLinearMap.norm_sub_le_of_coercive_of_symm`: for a symmetric coercive form the
  constant improves to `√(‖B‖ / α)`.

None of these results needs completeness or finite dimension: the existence of `u` and `u_h` is
the business of `ContinuousLinearMap.bijective_iff_infSup` and
`ContinuousLinearMap.bijective_restrict_iff`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemma 26.12 (Galerkin orthogonality), Lemma 26.13 (Céa's lemma),
  Lemma 26.14 (Babuška's bound) and Corollary 26.15 (convergence).
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (2.8.1).
* W. Han and K. Atkinson, *Theoretical Numerical Analysis*, 3rd ed., Springer, 2009,
  Proposition 9.1.3 and Theorem 9.2.1.
-/

public section

open Filter Metric Topology

namespace ContinuousLinearMap

section Field

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Galerkin orthogonality.** If `A u = ℓ` and `u_h ∈ X` solves the discrete problem
`A u_h w = ℓ w` for `w ∈ Y`, then the error is orthogonal to the test space:
`A (u - u_h) w = 0` for `w ∈ Y`. -/
theorem galerkin_orthogonality (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) {u : V} {uh : X} {ℓ : StrongDual 𝕜 W} (hu : A u = ℓ)
    (huh : ∀ w : Y, A uh w = ℓ w) : ∀ w : Y, A (u - uh) w = 0 := by
  intro w
  rw [map_sub, sub_apply, hu, huh, sub_self]

/-- **Babuška's bound.** Under the discrete inf-sup condition
`α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` on `X` with `α > 0`, an approximation `u_h ∈ X` whose error is
orthogonal to `Y` is quasi-optimal: `‖u - u_h‖ ≤ (1 + ‖A‖ / α) * infDist u X`. -/
theorem norm_sub_le_of_infSup (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) {u : V} {uh : X}
    (horth : ∀ w : Y, A (u - uh) w = 0) :
    ‖u - uh‖ ≤ (1 + ‖A‖ / α) * infDist u (X : Set V) := by
  refine le_mul_infDist (by positivity) ⟨0, X.zero_mem⟩ fun x hx ↦ ?_
  -- Stability applied to `u_h - x ∈ X`, whose form agrees with that of `u - x` on `Y`.
  have hw (w : Y) : A ((uh - ⟨x, hx⟩ : X) : V) w = A (u - x) w := by
    have hsub : ((uh - ⟨x, hx⟩ : X) : V) = (u - x) - (u - uh) := by simp
    rw [hsub, map_sub, sub_apply, horth, sub_zero]
  have hd : α * ‖(uh : V) - x‖ ≤ ‖A‖ * ‖u - x‖ := by
    refine ((hstab (uh - ⟨x, hx⟩)).trans' (le_of_eq (by simp))).trans
      (opNorm_le_bound _ (by positivity) fun w ↦ ?_)
    calc ‖(A ((uh - ⟨x, hx⟩ : X) : V)).comp Y.subtypeL w‖ = ‖A (u - x) w‖ := by
          rw [comp_apply, Submodule.subtypeL_apply, hw]
      _ ≤ ‖A (u - x)‖ * ‖(w : W)‖ := le_opNorm _ _
      _ ≤ ‖A‖ * ‖u - x‖ * ‖w‖ := by grw [le_opNorm A, Submodule.norm_coe]
  have hd' : ‖(uh : V) - x‖ ≤ ‖A‖ / α * ‖u - x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hα]
    exact hd
  calc ‖u - uh‖ ≤ ‖u - x‖ + ‖x - uh‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖u - x‖ + ‖(uh : V) - x‖ := by rw [norm_sub_rev x]
    _ ≤ ‖u - x‖ + ‖A‖ / α * ‖u - x‖ := by grw [hd']
    _ = (1 + ‖A‖ / α) * dist u x := by rw [dist_eq_norm]; ring

/-- **Convergence of Galerkin approximations.** Along a family of trial and test spaces
`X i`, `Y i` with discrete inf-sup constants bounded below by `α > 0`, approximations
`u_h i ∈ X i` with errors orthogonal to `Y i` converge to `u` along any filter on which the best
approximation errors `infDist u (X i)` tend to zero. -/
theorem tendsto_of_infSup {ι : Type*} {l : Filter ι} (A : V →L[𝕜] StrongDual 𝕜 W)
    (X : ι → Submodule 𝕜 V) (Y : ι → Submodule 𝕜 W) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ i, ∀ v : X i, α * ‖v‖ ≤ ‖(A v).comp (Y i).subtypeL‖) {u : V}
    {uh : ∀ i, X i} (horth : ∀ i, ∀ w : Y i, A (u - uh i) w = 0)
    (happrox : Tendsto (fun i ↦ infDist u (X i : Set V)) l (𝓝 0)) :
    Tendsto (fun i ↦ (uh i : V)) l (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa using happrox.const_mul (1 + ‖A‖ / α))
  rw [norm_sub_rev]
  exact A.norm_sub_le_of_infSup (X i) (Y i) hα (hstab i) (horth i)

end Field

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Céa's lemma.** For a bounded real form with `α ‖v‖ ^ 2 ≤ B v v` and `α > 0`, an
approximation `u_h ∈ X` whose error is orthogonal to `X` is quasi-optimal:
`‖u - u_h‖ ≤ ‖B‖ / α * infDist u X`. The form comparing with a single `v ∈ X` is
`LinearMap.norm_sub_le_div_mul_norm_sub`. -/
theorem norm_sub_le_of_coercive (B : V →L[ℝ] StrongDual ℝ V) (X : Submodule ℝ V) {α : ℝ}
    (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) {u : V} {uh : X}
    (horth : ∀ w : X, B (u - uh) w = 0) :
    ‖u - uh‖ ≤ ‖B‖ / α * infDist u (X : Set V) := by
  refine le_mul_infDist (by positivity) ⟨0, X.zero_mem⟩ fun x hx ↦ ?_
  rw [dist_eq_norm]
  refine B.toLinearMap₁₂.norm_sub_le_div_mul_norm_sub hα (fun v ↦ ?_) (fun v w ↦ ?_) uh.property
    hx fun w hw ↦ by simpa using horth ⟨w, hw⟩
  · rw [toLinearMap₁₂_apply_apply_apply, mul_assoc, ← sq]
    exact hB v
  · rw [toLinearMap₁₂_apply_apply_apply]
    exact (Real.le_norm_self _).trans (B.le_opNorm₂ v w)

/-- **Céa's lemma for a symmetric form.** If moreover `B` is symmetric, the constant improves to
`√(‖B‖ / α)`: `‖u - u_h‖ ≤ √(‖B‖ / α) * infDist u X`. In the energy norm `√(B v v)` the
Galerkin approximation is the best approximation. -/
theorem norm_sub_le_of_coercive_of_symm (B : V →L[ℝ] StrongDual ℝ V) (X : Submodule ℝ V)
    {α : ℝ} (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) (hsymm : ∀ v w, B v w = B w v)
    {u : V} {uh : X} (horth : ∀ w : X, B (u - uh) w = 0) :
    ‖u - uh‖ ≤ √(‖B‖ / α) * infDist u (X : Set V) := by
  refine le_mul_infDist (Real.sqrt_nonneg _) ⟨0, X.zero_mem⟩ fun x hx ↦ ?_
  -- With `e = u - u_h` and `d = u_h - x ∈ X`, `B (e + d) (e + d) = B e e + B d d ≥ B e e`.
  set e := u - uh
  set d := (uh : V) - x
  have hed : B e d = 0 := by simpa [d] using horth (uh - ⟨x, hx⟩)
  have hde : B d e = 0 := (hsymm d e).trans hed
  have hdd : 0 ≤ B d d := (hB d).trans' (by positivity)
  have hux : u - x = e + d := by simp [e, d]
  have henergy : α * ‖e‖ ^ 2 ≤ ‖B‖ * ‖u - x‖ ^ 2 :=
    calc α * ‖e‖ ^ 2 ≤ B e e := hB e
      _ ≤ B (u - x) (u - x) := by
          rw [hux]
          simp only [map_add, add_apply, hed, hde]
          linarith
      _ ≤ ‖B (u - x) (u - x)‖ := Real.le_norm_self _
      _ ≤ ‖B‖ * ‖u - x‖ * ‖u - x‖ := B.le_opNorm₂ _ _
      _ = ‖B‖ * ‖u - x‖ ^ 2 := by ring
  rw [dist_eq_norm, ← pow_le_pow_iff_left₀ (norm_nonneg e) (by positivity) two_ne_zero,
    mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' hα]
  exact henergy

end Real

end ContinuousLinearMap
