/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Bregman
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bregman distances and the Bregman error estimate of variational regularization

For an extended real function `J` on a real normed space `U` and a functional `p`, the Bregman
distance is `D_J^p(u, u₀) = J u - J u₀ - p (u - u₀)`; with `p` a subgradient of `J` at `u₀` it is
nonnegative and measures the gap between `J` and its affine minorant at `u₀`. Variational
regularization of `K u = f` with noisy data `fᵟ` minimizes `½ ‖K u - fᵟ‖² + α J u`, and under the
source condition `K* v ∈ ∂J(u†)` the error of a minimizer is controlled in the symmetric Bregman
distance. Subgradients are taken with `TauCeti.subdifferential` for the pairing
`(topDualPairing ℝ U).flip` of `U` with its dual.

## Main definitions

* `TauCeti.bregmanDist J p u u₀`: the Bregman distance, in `EReal`.
* `TauCeti.symmetricBregmanDist p p₀ u u₀`: the symmetric Bregman distance `(p - p₀) (u - u₀)`.
* `TauCeti.adjointFunctional K v`: the functional `⟪v, K ·⟫`.

## Main results

* `TauCeti.bregmanDist_nonneg`, `TauCeti.symmetricBregmanDist_nonneg`: nonnegativity for
  subgradients; `TauCeti.bregmanDist_add_bregmanDist`: the symmetric distance is the sum of the
  two Bregman distances; `TauCeti.bregmanDist_coe_fderiv`: for a real function and its derivative
  the Bregman distance is `TauCeti.bregmanDiv`.
* `TauCeti.le_of_mem_subdifferential_adjointFunctional`: the source condition selects a
  `J`-minimizing solution.
* `TauCeti.mem_subdifferential_of_isMinOn`: the optimality condition
  `K* (fᵟ - K u_α) / α ∈ ∂J(u_α)` at a minimizer.
* `TauCeti.symmetricBregmanDist_add_le`: the error estimate
  `D + ‖K u_α - fᵟ‖² / (2α) ≤ δ² / (2α) + α ‖v‖² / 2`, and `D ≤ ‖v‖ δ` at `α = δ / ‖v‖`.
* `TauCeti.mem_subdifferential_half_sq_norm_iff`, `TauCeti.symmetricBregmanDist_innerSL`,
  `TauCeti.adjointFunctional_mem_subdifferential_half_sq_norm_iff`: the quadratic case
  `J = ½ ‖·‖²`.

## References

* M. Benning and M. Burger, *Modern regularization methods for inverse problems*, Acta Numerica
  27 (2018), 1–111: Definition 3.3, p. 18; (5.4), p. 28; Definition 5.9, p. 33; Lemma 5.13, p. 34;
  Example 5.16, p. 36.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti

/-- A real number `c` with `0 ≤ c + t * q` for all `t ∈ (0, 1]` is nonnegative. -/
private theorem nonneg_of_forall_add_mul_nonneg {c q : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ c + t * q) : 0 ≤ c := by
  by_contra hneg
  rw [not_le] at hneg
  have ht : 0 < min 1 (-c / (|q| + 1)) :=
    lt_min one_pos (div_pos (neg_pos.mpr hneg) (by positivity))
  have h1 := h _ ht (min_le_left _ _)
  have h2 : min 1 (-c / (|q| + 1)) * (|q| + 1) ≤ -c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self q) ht.le
  linarith

section Bregman

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- **The Bregman distance** `D_J^p(u, u₀) = J u - J u₀ - p (u - u₀)` of an extended real function
`J`, for a functional `p`; it is used with `p` a subgradient of `J` at `u₀`. -/
def bregmanDist (J : U → EReal) (p : StrongDual ℝ U) (u u₀ : U) : EReal :=
  J u - J u₀ - ((p (u - u₀) : ℝ) : EReal)

/-- The Bregman distance is `J u - J u₀ - p (u - u₀)`. -/
theorem bregmanDist_def (J : U → EReal) (p : StrongDual ℝ U) (u u₀ : U) :
    bregmanDist J p u u₀ = J u - J u₀ - ((p (u - u₀) : ℝ) : EReal) := (rfl)

/-- **The symmetric Bregman distance** `(p - p₀) (u - u₀)`; it is used with subgradients `p` of
`J` at `u` and `p₀` of `J` at `u₀`, and is then the sum of the two Bregman distances. -/
def symmetricBregmanDist (p p₀ : StrongDual ℝ U) (u u₀ : U) : ℝ :=
  (p - p₀) (u - u₀)

/-- The symmetric Bregman distance is `(p - p₀) (u - u₀)`. -/
theorem symmetricBregmanDist_def (p p₀ : StrongDual ℝ U) (u u₀ : U) :
    symmetricBregmanDist p p₀ u u₀ = (p - p₀) (u - u₀) := (rfl)

/-- The symmetric Bregman distance is symmetric under exchanging the two pairs. -/
theorem symmetricBregmanDist_comm (p p₀ : StrongDual ℝ U) (u u₀ : U) :
    symmetricBregmanDist p p₀ u u₀ = symmetricBregmanDist p₀ p u₀ u := by
  rw [symmetricBregmanDist_def, symmetricBregmanDist_def, ← neg_sub p₀ p, ← neg_sub u₀ u,
    map_neg, neg_apply, neg_neg]

variable {J : U → EReal} {p p₀ : StrongDual ℝ U} {u u₀ : U}

/-- The Bregman distance between two points where `J` is finite, as a real number. -/
theorem bregmanDist_of_eq_coe {a b : ℝ} (hu : J u = a) (hu₀ : J u₀ = b) :
    bregmanDist J p u u₀ = ((a - b - p (u - u₀) : ℝ) : EReal) := by
  rw [bregmanDist_def, hu, hu₀, EReal.coe_sub, EReal.coe_sub]

/-- The Bregman distance from a point where `J` is `⊤` to a point where it is not is `⊤`. -/
theorem bregmanDist_of_eq_top (hu : J u = ⊤) (hu₀ : J u₀ ≠ ⊤) : bregmanDist J p u u₀ = ⊤ := by
  rw [bregmanDist_def, hu, EReal.top_sub hu₀, EReal.top_sub_coe]

/-- Where `J` is finite at both points, the symmetric Bregman distance is the sum of the two
Bregman distances `D_J^{p₀}(u, u₀) + D_J^{p}(u₀, u)`. -/
theorem bregmanDist_add_bregmanDist (hu : J u ≠ ⊤) (hu' : J u ≠ ⊥) (hu₀ : J u₀ ≠ ⊤)
    (hu₀' : J u₀ ≠ ⊥) :
    bregmanDist J p₀ u u₀ + bregmanDist J p u₀ u = (symmetricBregmanDist p p₀ u u₀ : ℝ) := by
  rw [bregmanDist_of_eq_coe (EReal.coe_toReal hu hu').symm (EReal.coe_toReal hu₀ hu₀').symm,
    bregmanDist_of_eq_coe (EReal.coe_toReal hu₀ hu₀').symm (EReal.coe_toReal hu hu').symm,
    ← EReal.coe_add, symmetricBregmanDist_def, sub_apply,
    ← neg_sub u u₀, map_neg]
  congr 1
  ring

/-- **Symmetric Bregman distances are nonnegative**: `(p - p₀) (u - u₀) ≥ 0` for subgradients
`p ∈ ∂J(u)` and `p₀ ∈ ∂J(u₀)`, by monotonicity of the subdifferential. -/
theorem symmetricBregmanDist_nonneg
    (hp : p ∈ subdifferential (topDualPairing ℝ U).flip J u)
    (hp₀ : p₀ ∈ subdifferential (topDualPairing ℝ U).flip J u₀) :
    0 ≤ symmetricBregmanDist p p₀ u u₀ := by
  have h := apply_le_apply_of_mem_subdifferential _ hp₀ hp
  rw [LinearMap.flip_apply, LinearMap.flip_apply, topDualPairing_apply,
    topDualPairing_apply] at h
  rw [symmetricBregmanDist_def, sub_apply]
  exact sub_nonneg.mpr h

/-- **Bregman distances are nonnegative**: `D_J^{p₀}(u, u₀) ≥ 0` for a subgradient `p₀ ∈ ∂J(u₀)`,
by the subgradient inequality. -/
theorem bregmanDist_nonneg (hp₀ : p₀ ∈ subdifferential (topDualPairing ℝ U).flip J u₀) (u : U) :
    0 ≤ bregmanDist J p₀ u u₀ := by
  have hbot := ne_bot_of_mem_subdifferential _ hp₀
  have htop := ne_top_of_mem_subdifferential _ hp₀
  rcases eq_or_ne (J u) ⊤ with hu | hu
  · rw [bregmanDist_of_eq_top hu htop]
    exact le_top
  have hu' := apply_ne_bot_of_mem_subdifferential _ hp₀ u
  have h := toReal_add_le_toReal_of_mem_subdifferential _ hp₀ hu
  rw [LinearMap.flip_apply, topDualPairing_apply] at h
  rw [bregmanDist_of_eq_coe (EReal.coe_toReal hu hu').symm (EReal.coe_toReal htop hbot).symm,
    EReal.coe_nonneg]
  linarith

end Bregman

/-- For a real function `ψ` and its derivative at `u₀`, the Bregman distance is the Bregman
divergence `TauCeti.bregmanDiv ψ u u₀`. -/
theorem bregmanDist_coe_fderiv {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (ψ : U → ℝ)
    (u u₀ : U) :
    bregmanDist (fun x ↦ (ψ x : EReal)) (fderiv ℝ ψ u₀) u u₀ = (bregmanDiv ψ u u₀ : ℝ) := by
  rw [bregmanDist_of_eq_coe (J := fun x ↦ (ψ x : EReal)) (a := ψ u) (b := ψ u₀) rfl rfl,
    bregmanDiv_def]

section Adjoint

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The functional `K* v = ⟪v, K ·⟫` on `U`, for a continuous linear map `K` from `U` to an inner
product space `V` and `v` in `V`. -/
def adjointFunctional (K : U →L[ℝ] V) (v : V) : StrongDual ℝ U :=
  (innerSL ℝ v).comp K

/-- The adjoint functional is `innerSL ℝ v` composed with `K`. -/
theorem adjointFunctional_def (K : U →L[ℝ] V) (v : V) :
    adjointFunctional K v = (innerSL ℝ v).comp K := (rfl)

/-- The adjoint functional at `u` is `⟪v, K u⟫`. -/
@[simp]
theorem adjointFunctional_apply (K : U →L[ℝ] V) (v : V) (u : U) :
    adjointFunctional K v u = ⟪v, K u⟫_ℝ := by
  rw [adjointFunctional_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

variable (K : U →L[ℝ] V) {J : U → EReal}

/-- **The source condition selects a `J`-minimizing solution**: if `K* v ∈ ∂J(u†)`, then `u†`
minimizes `J` on the solutions of `K u = K u†`, by the subgradient inequality with
`⟪v, K (u - u†)⟫ = 0`. -/
theorem le_of_mem_subdifferential_adjointFunctional {ud : U} {v : V}
    (hsrc : adjointFunctional K v ∈ subdifferential (topDualPairing ℝ U).flip J ud) {u : U}
    (hu : K u = K ud) : J ud ≤ J u := by
  have h := add_le_of_mem_subdifferential _ hsrc u
  rwa [LinearMap.flip_apply, topDualPairing_apply, adjointFunctional_apply, map_sub, hu,
    sub_self, inner_zero_right, EReal.coe_zero, add_zero] at h

/-- **Optimality condition of variational regularization**: at a minimizer `u_α` of
`½ ‖K u - fᵟ‖² + α J u` with `J` convex and never `⊥`, `α > 0` and `J u_α` finite,
`K* (fᵟ - K u_α) / α ∈ ∂J(u_α)`. The proof compares `u_α` with `u_α + t (u - u_α)` for
`t ∈ (0, 1]`, which gives `0 ≤ ⟪K u_α - fᵟ, K (u - u_α)⟫ + α (J u - J u_α)`. -/
theorem mem_subdifferential_of_isMinOn
    (hJ : Convex ℝ {p : U × ℝ | J p.1 ≤ p.2}) (hbot : ∀ u, J u ≠ ⊥) {α : ℝ} (hα : 0 < α)
    {fδ : V} {uα : U} (htop : J uα ≠ ⊤)
    (hmin : ∀ u, ((‖K uα - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J uα ≤
      ((‖K u - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J u) :
    adjointFunctional K (α⁻¹ • (fδ - K uα)) ∈
      subdifferential (topDualPairing ℝ U).flip J uα := by
  rw [mem_subdifferential_iff_forall_toReal_add_le _ hbot htop]
  intro u hu
  set a := (J uα).toReal
  set b := (J u).toReal
  set c := ⟪K uα - fδ, K (u - uα)⟫_ℝ with hc
  set q := ‖K (u - uα)‖ ^ 2 / 2 with hq
  have hJa : J uα = a := (EReal.coe_toReal htop (hbot uα)).symm
  have key (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : 0 ≤ c + α * (b - a) + t * q := by
    have hconv := le_coe_of_convex_epigraph hJ htop hu (sub_nonneg.mpr ht1) ht.le
      (sub_add_cancel 1 t)
    obtain ⟨d, hd⟩ : ∃ d : ℝ, J ((1 - t) • uα + t • u) = d :=
      ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv) (hbot _)).symm⟩
    have hm := hmin ((1 - t) • uα + t • u)
    rw [hd, EReal.coe_le_coe_iff] at hconv
    rw [hd, hJa, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hm
    have hK : K ((1 - t) • uα + t • u) - fδ = (K uα - fδ) + t • K (u - uα) := by
      simp only [map_add, map_smul, map_sub]
      module
    rw [hK, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at hm
    have h1 : α * d ≤ α * ((1 - t) * a + t * b) := mul_le_mul_of_nonneg_left hconv hα.le
    have h2 : t * 0 ≤ t * (c + α * (b - a) + t * q) := by
      rw [hq]
      linarith
    exact le_of_mul_le_mul_left h2 ht
  have h := nonneg_of_forall_add_mul_nonneg key
  rw [LinearMap.flip_apply, topDualPairing_apply, adjointFunctional_apply, inner_smul_left,
    ← neg_sub (K uα) fδ, inner_neg_left, RCLike.conj_to_real, ← hc]
  have h' : 0 ≤ α⁻¹ * (c + α * (b - a)) := mul_nonneg (inv_nonneg.mpr hα.le) h
  rw [mul_add, inv_mul_cancel_left₀ hα.ne'] at h'
  linarith

/-- The algebraic identity behind the Bregman error estimate: with `r = K u_α - fᵟ` and
`e = fᵟ - K u†`, the symmetric Bregman distance `D` between `K* v` at `u†` and
`K* (fᵟ - K u_α) / α` at `u_α` satisfies
`D + ‖r‖² / (2α) = ‖e‖² / (2α) + α ‖v‖² / 2 - ‖r + e + α v‖² / (2α)`. -/
theorem symmetricBregmanDist_adjointFunctional_add {α : ℝ} (hα : α ≠ 0)
    (fδ v : V) (ud uα : U) :
    symmetricBregmanDist (adjointFunctional K v) (adjointFunctional K (α⁻¹ • (fδ - K uα))) ud uα
        + ‖K uα - fδ‖ ^ 2 / (2 * α) =
      ‖fδ - K ud‖ ^ 2 / (2 * α) + α / 2 * ‖v‖ ^ 2 -
        ‖K uα - K ud + α • v‖ ^ 2 / (2 * α) := by
  have h1 : K uα - K ud + α • v = (K uα - fδ) + (fδ - K ud) + α • v := by abel
  have h2 : K (ud - uα) = -(K uα - fδ) - (fδ - K ud) := by
    rw [map_sub]
    abel
  rw [symmetricBregmanDist_def, sub_apply, adjointFunctional_apply,
    adjointFunctional_apply, h1, h2, ← neg_sub (K uα) fδ]
  generalize K uα - fδ = r
  generalize fδ - K ud = e
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [inner_sub_right, inner_neg_right, inner_neg_left, inner_smul_left, inner_smul_right,
    inner_add_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [real_inner_comm r v, real_inner_comm e v]
  field_simp
  ring

/-- The symmetric Bregman distance between `K* v` at `u†` and `K* (fᵟ - K u_α) / α` at `u_α`
satisfies `D + ‖K u_α - fᵟ‖² / (2α) ≤ δ² / (2α) + α ‖v‖² / 2` whenever `‖fᵟ - K u†‖ ≤ δ` and
`α > 0`. This is algebra: no property of `u_α`, `u†` or `v` is used. -/
theorem symmetricBregmanDist_adjointFunctional_add_le {α δ : ℝ} (hα : 0 < α)
    {fδ v : V} {ud uα : U} (hδ : ‖fδ - K ud‖ ≤ δ) :
    symmetricBregmanDist (adjointFunctional K v) (adjointFunctional K (α⁻¹ • (fδ - K uα))) ud uα
        + ‖K uα - fδ‖ ^ 2 / (2 * α) ≤ δ ^ 2 / (2 * α) + α / 2 * ‖v‖ ^ 2 := by
  rw [symmetricBregmanDist_adjointFunctional_add K hα.ne']
  have h1 : ‖fδ - K ud‖ ^ 2 / (2 * α) ≤ δ ^ 2 / (2 * α) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hδ 2) (by positivity)
  have h2 : 0 ≤ ‖K uα - K ud + α • v‖ ^ 2 / (2 * α) := by positivity
  linarith

/-- **Error estimate in the symmetric Bregman distance.** Let `u_α` minimize
`½ ‖K u - fᵟ‖² + α J u` with `J` convex and `α > 0`, let `‖fᵟ - K u†‖ ≤ δ`, and let the source
condition `K* v ∈ ∂J(u†)` hold. Then the symmetric Bregman distance `D` between `K* v` at `u†` and
`p_α = K* (fᵟ - K u_α) / α` at `u_α` is nonnegative,
`D + ‖K u_α - fᵟ‖² / (2α) ≤ δ² / (2α) + α ‖v‖² / 2`, and `D ≤ ‖v‖ δ` for `α = δ / ‖v‖`. -/
theorem symmetricBregmanDist_add_le
    (hJ : Convex ℝ {p : U × ℝ | J p.1 ≤ p.2}) {α δ : ℝ} (hα : 0 < α)
    {fδ : V} {ud uα : U} {v : V} (hfδ : ‖fδ - K ud‖ ≤ δ)
    (hmin : ∀ u, ((‖K uα - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J uα ≤
      ((‖K u - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J u)
    (hsrc : adjointFunctional K v ∈ subdifferential (topDualPairing ℝ U).flip J ud) :
    let D := symmetricBregmanDist (adjointFunctional K v)
      (adjointFunctional K (α⁻¹ • (fδ - K uα))) ud uα
    0 ≤ D ∧ D + ‖K uα - fδ‖ ^ 2 / (2 * α) ≤ δ ^ 2 / (2 * α) + α / 2 * ‖v‖ ^ 2 ∧
      (α = δ / ‖v‖ → D ≤ ‖v‖ * δ) := by
  intro D
  have hbot := apply_ne_bot_of_mem_subdifferential _ hsrc
  have htop : J uα ≠ ⊤ := fun h ↦ by
    have hm := hmin ud
    rw [h, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα), EReal.add_top_of_ne_bot
      (EReal.coe_ne_bot _), top_le_iff,
      ← EReal.coe_toReal (ne_top_of_mem_subdifferential _ hsrc) (hbot ud), ← EReal.coe_mul,
      ← EReal.coe_add] at hm
    exact EReal.coe_ne_top _ hm
  have hD : 0 ≤ D :=
    symmetricBregmanDist_nonneg hsrc (mem_subdifferential_of_isMinOn K hJ hbot hα htop hmin)
  have hle : D + ‖K uα - fδ‖ ^ 2 / (2 * α) ≤ δ ^ 2 / (2 * α) + α / 2 * ‖v‖ ^ 2 :=
    symmetricBregmanDist_adjointFunctional_add_le K hα hfδ
  refine ⟨hD, hle, fun hαδ ↦ ?_⟩
  have hv : ‖v‖ ≠ 0 := fun h ↦ hα.ne' (by rw [hαδ, h, div_zero])
  have h1 : δ ^ 2 / (2 * α) + α / 2 * ‖v‖ ^ 2 = ‖v‖ * δ := by
    have hδ : δ = α * ‖v‖ := by rw [hαδ, div_mul_cancel₀ _ hv]
    rw [hδ]
    field_simp
    ring
  have h2 : 0 ≤ ‖K uα - fδ‖ ^ 2 / (2 * α) := by positivity
  linarith

end Adjoint

section Quadratic

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The functional `⟪u, ·⟫` is a subgradient of `½ ‖·‖²` at `u`. -/
theorem innerSL_mem_subdifferential_half_sq_norm (u : H) :
    innerSL ℝ u ∈
      subdifferential (topDualPairing ℝ H).flip (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u := by
  rw [mem_subdifferential_coe_iff]
  intro x
  rw [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply]
  have h := norm_sub_sq_real x u
  have h' := sq_nonneg ‖x - u‖
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

/-- For `½ ‖·‖²` the symmetric Bregman distance between the subgradients `⟪u, ·⟫` and `⟪u₀, ·⟫`
is `‖u - u₀‖²`. -/
theorem symmetricBregmanDist_innerSL (u u₀ : H) :
    symmetricBregmanDist (innerSL ℝ u) (innerSL ℝ u₀) u u₀ = ‖u - u₀‖ ^ 2 := by
  rw [symmetricBregmanDist_def, ← map_sub, innerSL_apply_apply, real_inner_self_eq_norm_sq]

/-- **The quadratic case**: on a real inner product space the only subgradient of `½ ‖·‖²` at
`u` is the functional `⟪u, ·⟫`. -/
theorem mem_subdifferential_half_sq_norm_iff {u : H} {p : StrongDual ℝ H} :
    p ∈ subdifferential (topDualPairing ℝ H).flip (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u ↔
      p = innerSL ℝ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ innerSL_mem_subdifferential_half_sq_norm u⟩
  have key (w : H) : p w ≤ ⟪u, w⟫_ℝ := by
    refine sub_nonneg.mp (nonneg_of_forall_add_mul_nonneg (q := ‖w‖ ^ 2 / 2) fun t ht _ ↦ ?_)
    have hw := (mem_subdifferential_coe_iff _ _).mp h (u + t • w)
    rw [LinearMap.flip_apply, topDualPairing_apply, add_sub_cancel_left, map_smul, smul_eq_mul,
      norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hw
    have h2 : t * 0 ≤ t * (⟪u, w⟫_ℝ - p w + t * (‖w‖ ^ 2 / 2)) := by linarith
    exact le_of_mul_le_mul_left h2 ht
  ext w
  have h1 := key w
  have h2 := key (-w)
  rw [map_neg, inner_neg_right] at h2
  rw [innerSL_apply_apply]
  linarith

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- On Hilbert spaces the adjoint functional `K* v` is the inner product with the Hilbert adjoint
of `K` applied to `v`. -/
theorem adjointFunctional_eq_innerSL_adjoint (L : H →L[ℝ] V) (v : V) :
    adjointFunctional L v = innerSL ℝ (adjoint L v) := by
  ext x
  rw [adjointFunctional_apply, innerSL_apply_apply, adjoint_inner_left]

/-- For `½ ‖·‖²` on a Hilbert space the source condition `K* v ∈ ∂J(u)` reads `u = K* v`, with
the Hilbert adjoint. -/
theorem adjointFunctional_mem_subdifferential_half_sq_norm_iff (L : H →L[ℝ] V) {u : H} {v : V} :
    adjointFunctional L v ∈
        subdifferential (topDualPairing ℝ H).flip (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u ↔
      u = adjoint L v := by
  rw [adjointFunctional_eq_innerSL_adjoint, mem_subdifferential_half_sq_norm_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact ext_inner_right ℝ fun x ↦ by
    rw [← innerSL_apply_apply ℝ u, ← innerSL_apply_apply ℝ (adjoint L v), h]

end Quadratic

end TauCeti
