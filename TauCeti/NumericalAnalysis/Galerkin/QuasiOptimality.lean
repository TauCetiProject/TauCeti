/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Normed.Operator.Coercive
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

* `ContinuousLinearMap.norm_sub_le_of_le_norm_starProjection`: Babuška’s bound for an
  orthogonal Galerkin method on a real or complex inner product space.
* `ContinuousLinearMap.galerkin_orthogonality`: the error is orthogonal to the test space.
* `ContinuousLinearMap.norm_sub_le_of_infSup`: **Babuška's bound**. Under the discrete inf-sup
  condition with constant `α > 0`, `‖u - u_h‖ ≤ (1 + ‖A‖ / α) * infDist u X`.
* `ContinuousLinearMap.tendsto_of_infSup`: Galerkin approximations on subspaces with discrete
  inf-sup constants bounded below converge whenever the best approximation errors tend to zero.
* `ContinuousLinearMap.norm_sub_le_of_coercive`: **Céa's lemma**. For a coercive real form
  `α ‖v‖ ^ 2 ≤ B v v` and `Y = X`, `‖u - u_h‖ ≤ ‖B‖ / α * infDist u X`.
* `LinearMap.norm_map_sub_sq_eq_of_orthogonal`: the squared energy error splits into the
  squared discretization and solver errors under Galerkin orthogonality.
* `ContinuousLinearMap.apply_sub_sub_le_of_symm`: for a symmetric form that is nonnegative on
  `X`, the Galerkin approximation minimises the energy `B (u - x) (u - x)` over `x ∈ X`.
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
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Galerkin orthogonality.** If `A u = ℓ` and `u_h` solves the discrete problem
`A u_h w = ℓ w` for `w ∈ Y`, then the error is orthogonal to the test space:
`A (u - u_h) w = 0` for `w ∈ Y`. -/
theorem galerkin_orthogonality (A : V →L[𝕜] StrongDual 𝕜 W)
    (Y : Submodule 𝕜 W) {u uh : V} {ℓ : StrongDual 𝕜 W} (hu : A u = ℓ)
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
  refine le_mul_infDist ⟨0, X.zero_mem⟩ fun x hx ↦ ?_
  -- Stability applied to `u_h - x ∈ X`, whose form agrees with that of `u - x` on `Y`.
  have hw (w : Y) : A ((uh - ⟨x, hx⟩ : X) : V) w = A (u - x) w := by
    have hsub : ((uh - ⟨x, hx⟩ : X) : V) = (u - x) - (u - uh) := by simp
    rw [hsub, map_sub, sub_apply, horth, sub_zero]
  have heq : (A ((uh - ⟨x, hx⟩ : X) : V)).comp Y.subtypeL = (A (u - x)).comp Y.subtypeL := by
    ext w
    simpa only [comp_apply, Submodule.subtypeL_apply] using hw w
  have hd : α * ‖(uh : V) - x‖ ≤ ‖A‖ * ‖u - x‖ := calc
    _ ≤ ‖(A ((uh - ⟨x, hx⟩ : X) : V)).comp Y.subtypeL‖ := by
      simpa using hstab (uh - ⟨x, hx⟩)
    _ = ‖(A (u - x)).comp Y.subtypeL‖ := congrArg norm heq
    _ ≤ ‖A (u - x)‖ * ‖Y.subtypeL‖ := opNorm_comp_le _ _
    _ ≤ ‖A (u - x)‖ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left Y.norm_subtypeL_le (norm_nonneg (A (u - x)))
    _ ≤ ‖A‖ * ‖u - x‖ := A.le_opNorm _
  have hd' : ‖(uh : V) - x‖ ≤ ‖A‖ / α * ‖u - x‖ := by
    exact (le_div_iff₀' hα).2 hd |>.trans_eq (by ring)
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

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Céa's lemma.** For a bounded real form with `α ‖v‖ ^ 2 ≤ B v v` and `α > 0`, an
approximation `u_h ∈ X` whose error is orthogonal to `X` is quasi-optimal:
`‖u - u_h‖ ≤ ‖B‖ / α * infDist u X`. The form comparing with a single `v ∈ X` is
`LinearMap.norm_sub_le_div_mul_norm_sub`. -/
theorem norm_sub_le_of_coercive (B : V →L[ℝ] StrongDual ℝ V) (X : Submodule ℝ V) {α : ℝ}
    (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) {u : V} {uh : X}
    (horth : ∀ w : X, B (u - uh) w = 0) :
    ‖u - uh‖ ≤ ‖B‖ / α * infDist u (X : Set V) := by
  refine le_mul_infDist ⟨0, X.zero_mem⟩ fun x hx ↦ ?_
  rw [dist_eq_norm]
  refine B.toLinearMap₁₂.norm_sub_le_div_mul_norm_sub hα (fun v ↦ ?_) (fun v w ↦ ?_) uh.property
    hx fun w hw ↦ by simpa using horth ⟨w, hw⟩
  · rw [toLinearMap₁₂_apply_apply_apply, mul_assoc, ← sq]
    exact hB v
  · rw [toLinearMap₁₂_apply_apply_apply]
    exact (Real.le_norm_self _).trans (B.le_opNorm₂ v w)

/-- **Energy minimisation of Galerkin approximations.** For a symmetric real form `B` with
`0 ≤ B v v` for `v ∈ X`, an approximation `u_h ∈ X` whose error is orthogonal to `X` minimises
the energy `B (u - x) (u - x)` over `x ∈ X`. -/
theorem apply_sub_sub_le_of_symm (B : V →L[ℝ] StrongDual ℝ V) (X : Submodule ℝ V)
    (hpos : ∀ v ∈ X, 0 ≤ B v v) (hsymm : ∀ v w, B v w = B w v) {u : V} {uh : X}
    (horth : ∀ w : X, B (u - uh) w = 0) {x : V} (hx : x ∈ X) :
    B (u - uh) (u - uh) ≤ B (u - x) (u - x) := by
  -- With `e = u - u_h` and `d = u_h - x ∈ X`, `B (e + d) (e + d) = B e e + B d d ≥ B e e`.
  set e := u - uh
  set d := (uh : V) - x
  have hed : B e d = 0 := by simpa [d] using horth (uh - ⟨x, hx⟩)
  have hde : B d e = 0 := (hsymm d e).trans hed
  have hux : u - x = e + d := by simp [e, d]
  rw [hux]
  simp only [map_add, add_apply, hed, hde]
  linarith [hpos d (X.sub_mem uh.property hx)]

/-- **Céa's lemma for a symmetric form.** If moreover `B` is symmetric, the constant improves to
`√(‖B‖ / α)`: `‖u - u_h‖ ≤ √(‖B‖ / α) * infDist u X`. In the energy seminorm `√(B v v)` the
Galerkin approximation is the best approximation, `ContinuousLinearMap.apply_sub_sub_le_of_symm`. -/
theorem norm_sub_le_of_coercive_of_symm (B : V →L[ℝ] StrongDual ℝ V) (X : Submodule ℝ V)
    {α : ℝ} (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) (hsymm : ∀ v w, B v w = B w v)
    {u : V} {uh : X} (horth : ∀ w : X, B (u - uh) w = 0) :
    ‖u - uh‖ ≤ √(‖B‖ / α) * infDist u (X : Set V) := by
  refine le_mul_infDist ⟨0, X.zero_mem⟩ fun x hx ↦ ?_
  have henergy : α * ‖u - uh‖ ^ 2 ≤ ‖B‖ * ‖u - x‖ ^ 2 :=
    calc α * ‖u - uh‖ ^ 2 ≤ B (u - uh) (u - uh) := hB _
      _ ≤ B (u - x) (u - x) :=
          B.apply_sub_sub_le_of_symm X (fun v _ ↦ (hB v).trans' (by positivity)) hsymm horth hx
      _ ≤ ‖B (u - x) (u - x)‖ := Real.le_norm_self _
      _ ≤ ‖B‖ * ‖u - x‖ * ‖u - x‖ := B.le_opNorm₂ _ _
      _ = ‖B‖ * ‖u - x‖ ^ 2 := by ring
  rw [dist_eq_norm]
  have hsqrt : α * √(‖B‖ / α) ^ 2 = ‖B‖ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hsq : ‖u - uh‖ ^ 2 ≤ (√(‖B‖ / α) * ‖u - x‖) ^ 2 := by
    nlinarith [sq_nonneg (‖u - x‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

end Real

section InnerProductSpace

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Babuška's bound for an orthogonal Galerkin method.** Let `B` satisfy the discrete inf-sup
condition `γ ‖v‖ ≤ ‖P B v‖` on a subspace `X`, with `γ > 0` and `P` the orthogonal projection
onto `X`. If `u_h ∈ X` and `P B (u - u_h) = 0`, then
`‖u - u_h‖ ≤ (1 + ‖B‖ / γ) * infDist u X`. -/
theorem norm_sub_le_of_le_norm_starProjection (B : H →L[𝕜] H) (X : Submodule 𝕜 H)
    [X.HasOrthogonalProjection] {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ v : X, γ * ‖(v : H)‖ ≤ ‖X.starProjection (B v)‖) {u : H} {uh : X}
    (horth : X.starProjection (B (u - uh)) = 0) :
    ‖u - uh‖ ≤ (1 + ‖B‖ / γ) * infDist u (X : Set H) := by
  refine Metric.le_mul_infDist ⟨0, X.zero_mem⟩ fun x hx ↦ ?_
  have hsub : ((uh - ⟨x, hx⟩ : X) : H) = (u - x) - (u - uh) := by simp
  have hd : γ * ‖(uh : H) - x‖ ≤ ‖B‖ * ‖u - x‖ := calc
    _ ≤ ‖X.starProjection (B ((uh - ⟨x, hx⟩ : X) : H))‖ := by simpa using hstab (uh - ⟨x, hx⟩)
    _ = ‖X.starProjection (B (u - x))‖ := by
      rw [hsub, map_sub, map_sub, horth, sub_zero]
    _ ≤ ‖B (u - x)‖ := X.norm_starProjection_apply_le _
    _ ≤ ‖B‖ * ‖u - x‖ := B.le_opNorm _
  have hd' : ‖(uh : H) - x‖ ≤ ‖B‖ / γ * ‖u - x‖ :=
    ((le_div_iff₀' hγ).2 hd).trans_eq (by ring)
  calc ‖u - uh‖ ≤ ‖u - x‖ + ‖x - uh‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖u - x‖ + ‖(uh : H) - x‖ := by rw [norm_sub_rev x]
    _ ≤ ‖u - x‖ + ‖B‖ / γ * ‖u - x‖ := by grw [hd']
    _ = (1 + ‖B‖ / γ) * dist u x := by rw [dist_eq_norm]; ring

end InnerProductSpace

end ContinuousLinearMap

namespace LinearMap

open scoped InnerProductSpace

variable {𝕜 E H : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (G : E →ₗ[𝕜] H)
  {u : E} {W : Submodule 𝕜 E} {w : W}

/-- **Galerkin error splitting.** If `u - w` is orthogonal to the trial space in the
energy induced by `G`, the squared total error of a trial vector is the sum of the squared
discretization and solver errors. -/
theorem norm_map_sub_sq_eq_of_orthogonal (horth : ∀ v ∈ W, ⟪G (u - w.val), G v⟫_𝕜 = 0)
    (x : W) :
    ‖G (u - x.val)‖ ^ 2 = ‖G (u - w.val)‖ ^ 2 + ‖G (w.val - x.val)‖ ^ 2 := by
  simpa only [← map_add, sub_add_sub_cancel, sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (horth _ (W.sub_mem w.property x.property))

end LinearMap
