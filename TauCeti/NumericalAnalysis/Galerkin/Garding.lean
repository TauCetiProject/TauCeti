/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.Normed.Operator.Compact.CollectivelyCompact
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Galerkin methods under a Gårding inequality

Let `A` be a coercive operator on a Hilbert space `H` over `ℝ` or `ℂ`, `re ⟪v, A v⟫ ≥ α ‖v‖²`
with `α > 0`, let `T` be compact, and let `A + T` be injective. Then `A + T` is bijective. If
`V n` are finite-dimensional subspaces with `dist(u, V n) → 0` for every `u`, then for all large
`n` the Galerkin equation `⟪w, (A + T) (u - uₙ)⟫ = 0` for all `w ∈ V n` has exactly one solution
`uₙ ∈ V n`, and `‖u - uₙ‖ ≤ C dist(u, V n)` with `C` independent of `n` and `u`. The subspaces
need not be nested, and "for all large `n`" cannot be replaced by "for all `n`".

The proof gives a discrete inf-sup condition `γ ‖v‖ ≤ ‖Pₙ (A + T) v‖` for `v ∈ V n`, uniform in
large `n`, where `Pₙ` is the orthogonal projection onto `V n`. With `B = A + T` and the operator
`Θ = 1 - (T B⁻¹)†`, one has `⟪Θ v, B v⟫ = ⟪v, A v⟫`. The operator `(T B⁻¹)†` is compact and
`Pₙ → 1` pointwise, so `‖(Pₙ - 1) (T B⁻¹)†‖ → 0`, and for `v ∈ V n` the vector `Pₙ Θ v ∈ V n`
tests `B v` almost as well as `Θ v` does.

## Main results

* `ContinuousLinearMap.norm_sub_le_of_le_norm_starProjection`: under the discrete inf-sup
  condition `γ ‖v‖ ≤ ‖P B v‖` on a subspace `X` with orthogonal projection `P`, an element
  `u_h ∈ X` with `P B (u - u_h) = 0` satisfies `‖u - u_h‖ ≤ (1 + ‖B‖ / γ) dist(u, X)`.
* `ContinuousLinearMap.existsUnique_starProjection_apply_sub_eq_zero`: under that condition on a
  finite-dimensional `X`, for every `u` there is exactly one `u_h ∈ X` with `P B (u - u_h) = 0`.
* `ContinuousLinearMap.sub_mul_norm_le_norm_starProjection_of_le_re_inner`: if
  `α ‖v‖² ≤ re ⟪v - C v, B v⟫` for all `v`, then
  `(α - ‖(P - 1) C‖ ‖B‖) ‖v‖ ≤ ‖1 - C‖ ‖P B v‖` for `v ∈ X`.
* `TauCeti.isInvertible_add_of_coercive_of_isCompactOperator`: an injective compact
  perturbation of a coercive operator is invertible.
* `TauCeti.exists_eventually_mul_norm_le_norm_starProjection_of_garding`: the uniform discrete
  inf-sup condition for all large `n`.
* `TauCeti.eventually_galerkin_quasiOptimal_of_garding`: bijectivity, the uniform discrete
  inf-sup condition, and unique solvability with the quasi-optimal error bound.

## References

* S. A. Sauter, C. Schwab, *Boundary Element Methods*, Springer Series in Computational
  Mathematics 39, Springer, 2011, Theorem 4.2.9 and Remark 4.2.8, p. 229.
* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences 82, Springer,
  2014, Theorem 13.7, p. 244.

The statement follows B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/BoundaryElements/LayerPotentials.lean` (`eventually_galerkin_wellPosed_compactPerturbation`),
which treats `ℂ` with coercivity in modulus through the Galerkin projections of `A`. The proof
here, through the adjoint of `T B⁻¹` and the orthogonal projections, is different, and adds the
bijectivity and the discrete inf-sup condition.
-/

public section

open Filter Topology Metric
open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

namespace ContinuousLinearMap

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
  have hd : γ * ‖(uh : H) - x‖ ≤ ‖B‖ * ‖u - x‖ := calc
    _ ≤ ‖X.starProjection (B ((uh - ⟨x, hx⟩ : X) : H))‖ := by simpa using hstab (uh - ⟨x, hx⟩)
    _ = ‖X.starProjection (B (u - x))‖ := by
      rw [show ((uh - ⟨x, hx⟩ : X) : H) = (u - x) - (u - uh) by simp, map_sub, map_sub, horth,
        sub_zero]
    _ ≤ ‖B (u - x)‖ := X.norm_starProjection_apply_le _
    _ ≤ ‖B‖ * ‖u - x‖ := B.le_opNorm _
  have hd' : ‖(uh : H) - x‖ ≤ ‖B‖ / γ * ‖u - x‖ :=
    ((le_div_iff₀' hγ).2 hd).trans_eq (by ring)
  calc ‖u - uh‖ ≤ ‖u - x‖ + ‖x - uh‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖u - x‖ + ‖(uh : H) - x‖ := by rw [norm_sub_rev x]
    _ ≤ ‖u - x‖ + ‖B‖ / γ * ‖u - x‖ := by grw [hd']
    _ = (1 + ‖B‖ / γ) * dist u x := by rw [dist_eq_norm]; ring

/-- **Unique solvability of an orthogonal Galerkin method.** Let `B` satisfy the discrete
inf-sup condition `γ ‖v‖ ≤ ‖P B v‖` on a finite-dimensional subspace `X`, with `γ > 0` and `P`
the orthogonal projection onto `X`. Then for every `u` there is exactly one `u_h ∈ X` with
`P B (u - u_h) = 0`. -/
theorem existsUnique_starProjection_apply_sub_eq_zero (B : H →L[𝕜] H) (X : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 X] {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ v : X, γ * ‖(v : H)‖ ≤ ‖X.starProjection (B v)‖) (u : H) :
    ∃! uh : X, X.starProjection (B (u - uh)) = 0 := by
  -- The Galerkin operator `v ↦ P B v` on `X` is injective, hence surjective.
  obtain ⟨L, hL⟩ : ∃ L : X →ₗ[𝕜] X, ∀ v : X, (L v : H) = X.starProjection (B v) :=
    ⟨X.orthogonalProjectionOnto.toLinearMap ∘ₗ B.toLinearMap ∘ₗ X.subtype, fun v ↦ rfl⟩
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ by
    have h := hstab v
    rw [← hL, hv, Submodule.coe_zero, norm_zero] at h
    exact Subtype.ext (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (v : H)])
      (norm_nonneg _)))
  obtain ⟨uh, huh⟩ := (LinearMap.injective_iff_surjective.1 hinj) (X.orthogonalProjectionOnto (B u))
  have key (v : X) : X.starProjection (B (u - v)) = 0 ↔ L v = X.orthogonalProjectionOnto (B u) := by
    rw [map_sub, map_sub, sub_eq_zero, ← hL, Submodule.starProjection_apply, eq_comm,
      Subtype.ext_iff]
  exact ⟨uh, (key uh).2 huh, fun v hv ↦ hinj (((key v).1 hv).trans huh.symm)⟩

/-- **A discrete inf-sup bound from a test operator.** Let `α ‖v‖² ≤ re ⟪v - C v, B v⟫` for all
`v`, and let `P` be the orthogonal projection onto a subspace `X`. Then for `v ∈ X`,
`(α - ‖(P - 1) C‖ ‖B‖) ‖v‖ ≤ ‖1 - C‖ ‖P B v‖`: the vector `P (v - C v) ∈ X` tests `B v` as
`v - C v` does, up to `‖(P - 1) C‖ ‖B‖ ‖v‖²`. -/
theorem sub_mul_norm_le_norm_starProjection_of_le_re_inner (B C : H →L[𝕜] H)
    (X : Submodule 𝕜 H) [X.HasOrthogonalProjection] {α : ℝ}
    (hC : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v - C v, B v⟫_𝕜) {v : H} (hv : v ∈ X) :
    (α - ‖(X.starProjection - 1) ∘L C‖ * ‖B‖) * ‖v‖ ≤ ‖1 - C‖ * ‖X.starProjection (B v)‖ := by
  have hsplit : v - C v = X.starProjection (v - C v) + ((X.starProjection - 1) ∘L C) v := by
    simp [Submodule.starProjection_eq_self_iff.2 hv]
  have h1 : RCLike.re ⟪X.starProjection (v - C v), B v⟫_𝕜 ≤
      ‖1 - C‖ * ‖v‖ * ‖X.starProjection (B v)‖ := by
    rw [Submodule.inner_starProjection_left_eq_right]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    gcongr
    exact (1 - C).le_opNorm v
  have h2 : RCLike.re ⟪((X.starProjection - 1) ∘L C) v, B v⟫_𝕜 ≤
      ‖(X.starProjection - 1) ∘L C‖ * ‖v‖ * (‖B‖ * ‖v‖) := by
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    gcongr <;> exact le_opNorm _ _
  have h := hC v
  rw [hsplit, inner_add_left, map_add] at h
  rcases (norm_nonneg v).eq_or_lt with hv0 | hv0
  · rw [← hv0, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ hv0
    linarith

end ContinuousLinearMap

namespace TauCeti

variable [CompleteSpace H]

/-- **An injective compact perturbation of a coercive operator is invertible.** If
`re ⟪v, A v⟫ ≥ α ‖v‖²` with `α > 0`, `T` is compact and `A + T` is injective, then `A + T` is
invertible: `A` is invertible, so `A + T` is Fredholm of index zero. -/
theorem isInvertible_add_of_coercive_of_isCompactOperator {A T : H →L[𝕜] H} {α : ℝ}
    (hα : 0 < α) (hA : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜) (hT : IsCompactOperator T)
    (hinj : Function.Injective (A + T)) : (A + T).IsInvertible := by
  have hA' : A.IsInvertible := ContinuousLinearMap.isInvertible_iff_isUnit.2 <|
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := ⟨α, hα.le⟩) hα fun v ↦ by
      rw [mul_comm, norm_inner_symm]
      exact (hA v).trans (RCLike.re_le_norm _)
  refine (hA'.isFredholm.add_of_isCompactOperator hT).isInvertible_of_injective_of_index_eq_zero
    hinj ?_
  rw [ContinuousLinearMap.index_add_of_isCompactOperator hA'.isFredholm hT]
  exact ContinuousLinearMap.index_eq_zero_of_bijective A hA'.bijective

/-- **The uniform discrete inf-sup condition under a Gårding inequality.** Let
`re ⟪v, A v⟫ ≥ α ‖v‖²` with `α > 0`, let `T` be compact and `A + T` invertible, and let the
orthogonal projections `Pₙ` onto subspaces `V n` converge pointwise to the identity. Then there
is `γ > 0` with `γ ‖v‖ ≤ ‖Pₙ (A + T) v‖` for all `v ∈ V n` and all large `n`. -/
theorem exists_eventually_mul_norm_le_norm_starProjection_of_garding {A T : H →L[𝕜] H} {α : ℝ}
    (hα : 0 < α) (hA : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜) (hT : IsCompactOperator T)
    (hB : (A + T).IsInvertible) (V : ℕ → Submodule 𝕜 H) [∀ n, (V n).HasOrthogonalProjection]
    (hV : ∀ u, Tendsto (fun n ↦ (V n).starProjection u) atTop (𝓝 u)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ v ∈ V n,
      γ * ‖v‖ ≤ ‖(V n).starProjection ((A + T) v)‖ := by
  obtain ⟨e, he⟩ := hB
  -- `C = (T B⁻¹)†` is compact, and `Θ = 1 - C` satisfies `⟪Θ v, B v⟫ = ⟪v, A v⟫`.
  obtain ⟨C, hC, hCv⟩ : ∃ C : H →L[𝕜] H, IsCompactOperator C ∧
      ∀ v, ⟪C v, (A + T) v⟫_𝕜 = ⟪v, T v⟫_𝕜 :=
    ⟨ContinuousLinearMap.adjoint (T ∘L (e.symm : H →L[𝕜] H)),
      (hT.comp_clm (e.symm : H →L[𝕜] H)).adjoint, fun v ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ← he]
        simp⟩
  have hΘ (v : H) : α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v - C v, (A + T) v⟫_𝕜 := by
    rw [inner_sub_left, hCv, add_apply, inner_add_right, add_sub_cancel_right]
    exact hA v
  have hsmall := (hC.tendsto_norm_sub_comp (L := fun n ↦ (V n).starProjection) (L₀ := 1)
    (by simpa using hV)).eventually_lt_const
      (show 0 < α / (2 * (‖A + T‖ + 1)) by positivity)
  refine ⟨α / (2 * (‖1 - C‖ + 1)), by positivity, hsmall.mono fun n hn v hv ↦ ?_⟩
  have h := (A + T).sub_mul_norm_le_norm_starProjection_of_le_re_inner C (V n) hΘ hv
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : ‖((V n).starProjection - 1) ∘L C‖ * ‖A + T‖ * ‖v‖ ≤ α / 2 * ‖v‖ := by
    gcongr
    nlinarith [norm_nonneg (((V n).starProjection - 1) ∘L C), norm_nonneg (A + T)]
  nlinarith [norm_nonneg ((V n).starProjection ((A + T) v)), norm_nonneg (1 - C)]

/-- **Galerkin methods under a Gårding inequality.** Let `re ⟪v, A v⟫ ≥ α ‖v‖²` with `α > 0`,
let `T` be compact and `A + T` injective, and let the finite-dimensional subspaces `V n`
approximate every element: `infDist u (V n) → 0`. Then `A + T` is bijective, and there are
`γ > 0` and `C` such that for all large `n` the discrete inf-sup condition
`γ ‖v‖ ≤ ‖Pₙ (A + T) v‖` holds on `V n`, and for every `u` the Galerkin equation
`⟪w, (A + T) (u - u_h)⟫ = 0` for all `w ∈ V n` has exactly one solution `u_h ∈ V n`, which
satisfies `‖u - u_h‖ ≤ C * infDist u (V n)`. -/
theorem eventually_galerkin_quasiOptimal_of_garding (A T : H →L[𝕜] H) {α : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜) (hT : IsCompactOperator T)
    (hinj : Function.Injective (A + T)) (V : ℕ → Submodule 𝕜 H)
    [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ u, Tendsto (fun n ↦ Metric.infDist u (V n : Set H)) atTop (𝓝 0)) :
    Function.Bijective (A + T) ∧
      ∃ γ C : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n ≥ N,
        (∀ v : V n, γ * ‖(v : H)‖ ≤ ‖(V n).starProjection ((A + T) v)‖) ∧
        ∀ u : H, ∃! uh : V n, (∀ w : V n, ⟪(w : H), (A + T) (u - uh)⟫_𝕜 = 0) ∧
          ‖u - uh‖ ≤ C * Metric.infDist u (V n : Set H) := by
  have hB := isInvertible_add_of_coercive_of_isCompactOperator hα hA hT hinj
  -- The projections converge pointwise, since `‖u - Pₙ u‖` is the distance of `u` to `V n`.
  have hP (u : H) : Tendsto (fun n ↦ (V n).starProjection u) atTop (𝓝 u) :=
    Submodule.tendsto_starProjection_self_of_tendsto_infDist (hV u)
  obtain ⟨γ, hγ, hev⟩ :=
    exists_eventually_mul_norm_le_norm_starProjection_of_garding hα hA hT hB V hP
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨hB.bijective, γ, 1 + ‖A + T‖ / γ, hγ, N, fun n hn ↦ ?_⟩
  have hstab (v : V n) : γ * ‖(v : H)‖ ≤ ‖(V n).starProjection ((A + T) v)‖ := hN n hn v v.property
  have key (y : H) : (∀ w : V n, ⟪(w : H), y⟫_𝕜 = 0) ↔ (V n).starProjection y = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h w ↦ h w w.property⟩
  refine ⟨hstab, fun u ↦ ?_⟩
  obtain ⟨uh, huh, huniq⟩ :=
    (A + T).existsUnique_starProjection_apply_sub_eq_zero (V n) hγ hstab u
  exact ⟨uh, ⟨(key _).2 huh, (A + T).norm_sub_le_of_le_norm_starProjection (V n) hγ hstab huh⟩,
    fun v hv ↦ huniq v ((key _).1 hv.1)⟩

end TauCeti
