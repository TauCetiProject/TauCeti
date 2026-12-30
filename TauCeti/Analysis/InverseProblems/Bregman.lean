/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint.Functional
public import TauCeti.Analysis.Convex.Bregman
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic
public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Bregman distances and the Bregman error estimate of variational regularization

Variational regularization of `K u = f` with noisy data `fᵟ` minimizes
`½ ‖K u - fᵟ‖² + α J u`. Under the source condition `K* v ∈ ∂J(u†)`, the error of a minimizer
is controlled in the symmetric Bregman distance of `TauCeti.Analysis.Convex.Bregman`.
Subgradients are taken with `TauCeti.subdifferential` for the pairing
`(topDualPairing ℝ U).flip` of `U` with its dual. The adjoint functional `K* v = ⟪v, K ·⟫` is
provided by `TauCeti.Analysis.InnerProductSpace.Adjoint.Functional`.

## Main results

* `TauCeti.le_of_mem_subdifferential_adjointFunctional`: the source condition selects a
  `J`-minimizing solution.
* `TauCeti.mem_subdifferential_of_isMinOn`: the optimality condition
  `K* (fᵟ - K u_α) / α ∈ ∂J(u_α)` at a minimizer.
* `TauCeti.symmetricBregmanDist_add_le`: the error estimate
  `D + ‖K u_α - fᵟ‖² / (2α) ≤ δ² / (2α) + α ‖v‖² / 2`, and `D ≤ ‖v‖ δ` at `α = δ / ‖v‖`.
* `TauCeti.adjointFunctional_mem_subdifferential_half_sq_norm_iff`: for `J = ½ ‖·‖²`,
  the source condition reads `u = K* v` with the Hilbert adjoint.
* `ContinuousLinearMap.isMinOn_half_sq_norm_sub_add_mul_half_sq_norm_iff`: for `J = ½ ‖·‖²` the
  minimizer `u_α` is the Tikhonov solution `R_α fᵟ`.
* `ContinuousLinearMap.norm_tikhonov_sub_sq_add_le`,
  `ContinuousLinearMap.norm_tikhonov_sub_le_sqrt`: for `J = ½ ‖·‖²` the symmetric Bregman distance
  is `‖R_α fᵟ - u†‖²`, so the error estimate bounds the Tikhonov error, by `√(‖v‖ δ)` at
  `α = δ / ‖v‖` when `u† = K* v`.

The results on Tikhonov regularization hold over `𝕜 = ℝ` or `ℂ`: the Bregman estimate is applied
to the underlying real Hilbert spaces.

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

section Adjoint

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (K : U →L[ℝ] V) {J : U → EReal}

/-- **The source condition selects a `J`-minimizing solution**: if `K* v ∈ ∂J(u†)`, then `u†`
minimizes `J` on the solutions of `K u = K u†`. -/
theorem le_of_mem_subdifferential_adjointFunctional {ud : U} {v : V}
    (hsrc : adjointFunctional K v ∈ subdifferential (topDualPairing ℝ U).flip J ud) {u : U}
    (hu : K u = K ud) : J ud ≤ J u := by
  have h := add_le_of_mem_subdifferential _ hsrc u
  simpa [map_sub, hu] using h

/-- **Optimality condition of variational regularization**: at a minimizer `u_α` of
`½ ‖K u - fᵟ‖² + α J u` with `J` convex and never `⊥`, `α > 0` and `J` finite somewhere,
`K* (fᵟ - K u_α) / α ∈ ∂J(u_α)`. -/
theorem mem_subdifferential_of_isMinOn
    (hJ : Convex ℝ {p : U × ℝ | J p.1 ≤ p.2}) (hbot : ∀ u, J u ≠ ⊥) {α : ℝ} (hα : 0 < α)
    {fδ : V} {uα ud : U} (htop : J ud ≠ ⊤)
    (hmin : ∀ u, ((‖K uα - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J uα ≤
      ((‖K u - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * J u) :
    adjointFunctional K (α⁻¹ • (fδ - K uα)) ∈
      subdifferential (topDualPairing ℝ U).flip J uα := by
  have htop : J uα ≠ ⊤ := by
    apply EReal.ne_top_of_coe_mul_ne_top hα
    apply (EReal.add_ne_top_iff_ne_top_right (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp
    exact ne_top_of_le_ne_top
      (EReal.add_ne_top (EReal.coe_ne_top _) (by simp [EReal.mul_ne_top, hα.le, htop])) (hmin ud)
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
    rw [hd, hJa] at hm
    norm_cast at hm
    have hK : K ((1 - t) • uα + t • u) - fδ = (K uα - fδ) + t • K (u - uα) := by
      simp only [map_add, map_smul, map_sub]
      module
    rw [hK, norm_add_smul_sq_real_inner] at hm
    have h1 : α * d ≤ α * ((1 - t) * a + t * b) := mul_le_mul_of_nonneg_left hconv hα.le
    have h2 : t * 0 ≤ t * (c + α * (b - a) + t * q) := by
      rw [hq]
      linarith
    exact le_of_mul_le_mul_left h2 ht
  have h : 0 ≤ c + α * (b - a) :=
    le_of_forall_mem_Ioc_mul_le (C := q) one_pos fun t ht ↦ key t ht.1 ht.2
  have h' : 0 ≤ α⁻¹ * (c + α * (b - a)) := mul_nonneg (inv_nonneg.mpr hα.le) h
  rw [mul_add, inv_mul_cancel_left₀ hα.ne'] at h'
  -- the pairing of the candidate subgradient with `u - u_α` is `-c / α`
  have hpair : (topDualPairing ℝ U).flip (u - uα) (adjointFunctional K (α⁻¹ • (fδ - K uα))) =
      α⁻¹ * ⟪fδ - K uα, K (u - uα)⟫_ℝ := by
    simp only [LinearMap.flip_apply, topDualPairing_apply, adjointFunctional_apply,
      real_inner_smul_left]
  have hc' : ⟪fδ - K uα, K (u - uα)⟫_ℝ = -c := by
    rw [hc, ← inner_neg_left, neg_sub]
  rw [hpair, hc', mul_neg]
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
  rw [norm_add_smul_sq_real_inner, norm_add_sq_real]
  simp only [inner_sub_right, inner_neg_right, inner_neg_left, inner_smul_left,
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

/-- At `α = δ / c` the two terms of the bound `δ² / (2α) + α c² / 2` are both `c δ / 2`, so the
bound is `c δ`. -/
private theorem le_mul_of_add_sq_div_le {D r c α δ : ℝ} (hα : 0 < α) (hαδ : α = δ / c)
    (h : D + r ^ 2 / (2 * α) ≤ δ ^ 2 / (2 * α) + α / 2 * c ^ 2) : D ≤ c * δ := by
  have hc : c ≠ 0 := fun h0 ↦ hα.ne' (by rw [hαδ, h0, div_zero])
  have h1 : δ ^ 2 / (2 * α) + α / 2 * c ^ 2 = c * δ := by
    have hδ : δ = α * c := by rw [hαδ, div_mul_cancel₀ _ hc]
    rw [hδ]
    field_simp
    ring
  have h2 : 0 ≤ r ^ 2 / (2 * α) := by positivity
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
  have hD : 0 ≤ D := symmetricBregmanDist_nonneg hsrc
    (mem_subdifferential_of_isMinOn K hJ hbot hα (ne_top_of_mem_subdifferential _ hsrc) hmin)
  have hle : D + ‖K uα - fδ‖ ^ 2 / (2 * α) ≤ δ ^ 2 / (2 * α) + α / 2 * ‖v‖ ^ 2 :=
    symmetricBregmanDist_adjointFunctional_add_le K hα hfδ
  exact ⟨hD, hle, fun hαδ ↦ le_mul_of_add_sq_div_le hα hαδ hle⟩

end Adjoint

section Quadratic

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- For `½ ‖·‖²` on a Hilbert space the source condition `K* v ∈ ∂J(u)` reads `u = K* v`, with
the Hilbert adjoint. -/
theorem adjointFunctional_mem_subdifferential_half_sq_norm_iff (L : H →L[ℝ] V) {u : H} {v : V} :
    adjointFunctional L v ∈
        subdifferential (topDualPairing ℝ H).flip (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u ↔
      u = adjoint L v := by
  rw [adjointFunctional_eq_innerSL_adjoint, mem_subdifferential_half_sq_norm_iff, innerSL_inj,
    eq_comm]

end Quadratic

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {𝕜 H V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- **Quadratic variational regularization is Tikhonov regularization.** For `α > 0`, `u_α`
minimizes `½ ‖K u - fᵟ‖² + α (½ ‖u‖²)` exactly when `u_α = R_α fᵟ` is the Tikhonov solution
with parameter `α`. -/
theorem isMinOn_half_sq_norm_sub_add_mul_half_sq_norm_iff (L : H →L[𝕜] V) {α : ℝ} (hα : 0 < α)
    (fδ : V) (uα : H) :
    IsMinOn (fun u ↦ ((‖L u - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * ((‖u‖ ^ 2 / 2 : ℝ) : EReal))
      Set.univ uα ↔ uα = tikhonov L α fδ := by
  have hlt := (tikhonov_spec L hα fδ).2.2.2
  have hcoe (u : H) :
      ((‖L u - fδ‖ ^ 2 / 2 : ℝ) : EReal) + (α : EReal) * ((‖u‖ ^ 2 / 2 : ℝ) : EReal) =
        (((‖L u - fδ‖ ^ 2 + α * ‖u‖ ^ 2) / 2 : ℝ) : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_add, add_div, mul_div_assoc]
  simp only [isMinOn_univ_iff, hcoe, EReal.coe_le_coe_iff]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, ?_⟩
  · linarith [hlt uα hne, h (tikhonov L α fδ)]
  · rintro rfl u
    rcases eq_or_ne u (tikhonov L α fδ) with rfl | hne
    · exact le_rfl
    · linarith [hlt u hne]

/-- **The Bregman error estimate for Tikhonov regularization.** Let `α > 0`, let `u† = K* v`
and `‖fᵟ - K u†‖ ≤ δ`. The Tikhonov solution `u_α = R_α fᵟ` satisfies
`‖u_α - u†‖² + ‖K u_α - fᵟ‖² / (2α) ≤ δ² / (2α) + α ‖v‖² / 2`: the Bregman error estimate for
`J = ½ ‖·‖²`, whose symmetric Bregman distance is the squared distance. -/
theorem norm_tikhonov_sub_sq_add_le (L : H →L[𝕜] V) {α δ : ℝ} (hα : 0 < α) {fδ v : V} {ud : H}
    (hud : adjoint L v = ud) (hδ : ‖fδ - L ud‖ ≤ δ) :
    ‖tikhonov L α fδ - ud‖ ^ 2 + ‖L (tikhonov L α fδ) - fδ‖ ^ 2 / (2 * α) ≤
      δ ^ 2 / (2 * α) + α / 2 * ‖v‖ ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal 𝕜 V
  have hadj (y : V) : adjoint (L.restrictScalars ℝ) y = adjoint L y := by
    rw [adjoint_restrictScalars, coe_restrictScalars']
  -- The normal equation `α u_α + K* K u_α = K* fᵟ` makes `K* (fᵟ - K u_α) / α = ⟪u_α, ·⟫`.
  have hnormal := (tikhonov_spec L hα fδ).2.1
  have hp : adjointFunctional (L.restrictScalars ℝ) (α⁻¹ • (fδ - L (tikhonov L α fδ))) =
      innerSL ℝ (tikhonov L α fδ) := by
    rw [adjointFunctional_eq_innerSL_adjoint, map_smul, hadj, map_sub, ← hnormal,
      add_sub_cancel_right, ← RCLike.real_smul_eq_coe_smul, inv_smul_smul₀ hα.ne']
  have h := symmetricBregmanDist_adjointFunctional_add_le (L.restrictScalars ℝ) hα (v := v)
    (uα := tikhonov L α fδ) hδ
  rwa [coe_restrictScalars', hp, adjointFunctional_eq_innerSL_adjoint, hadj, hud,
    symmetricBregmanDist_innerSL, norm_sub_rev] at h

/-- **The rate `√(‖v‖ δ)` of Tikhonov regularization in the range of `K*`.** Let `u† = K* v` with
`v ≠ 0`, and `‖fᵟ - K u†‖ ≤ δ` with `δ > 0`. The parameter `α = δ / ‖v‖` gives
`‖R_α fᵟ - u†‖ ≤ √(‖v‖ δ)`. -/
theorem norm_tikhonov_sub_le_sqrt (L : H →L[𝕜] V) {δ : ℝ} (hδ0 : 0 < δ) {fδ v : V} {ud : H}
    (hv : v ≠ 0) (hud : adjoint L v = ud) (hδ : ‖fδ - L ud‖ ≤ δ) :
    ‖tikhonov L (δ / ‖v‖) fδ - ud‖ ≤ √(‖v‖ * δ) := by
  have hα : 0 < δ / ‖v‖ := div_pos hδ0 (norm_pos_iff.2 hv)
  exact Real.le_sqrt_of_sq_le
    (le_mul_of_add_sq_div_le hα rfl (L.norm_tikhonov_sub_sq_add_le hα hud hδ))

end ContinuousLinearMap
