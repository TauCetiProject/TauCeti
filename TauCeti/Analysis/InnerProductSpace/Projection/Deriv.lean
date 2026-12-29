/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.InnerProductSpace.Projection.Asymptotics

/-!
# The derivative of the projection onto a moving line

Let `E` be a real inner product space. On the nonzero vectors, the orthogonal projection
`P(v) = (ℝ ∙ v).starProjection` onto the line spanned by `v` is differentiable
(`TauCeti.hasFDerivAt_starProjection_span_singleton`). Its derivative in the direction `w` is

`P'(v) w = ‖v‖⁻² (⟪v, ·⟫ a + ⟪a, ·⟫ v)`, where `a = (ℝ ∙ v)ᗮ.starProjection w`

(`TauCeti.starProjectionSpanSingletonFDeriv`): only the part `a` of `w` orthogonal to `v` moves
the line, and moving `v` along itself does not move it
(`TauCeti.starProjectionSpanSingletonFDeriv_apply_self`). Since `a ⊥ v`, the operator norm
of `P'(v) w` is exactly `‖a‖ / ‖v‖` (`TauCeti.norm_starProjectionSpanSingletonFDeriv_apply`), so
`‖P'(v)‖ ≤ ‖v‖⁻¹`: the line turns at most at the rate `‖v'‖ / ‖v‖`. The projection onto the
orthogonal hyperplane `(ℝ ∙ v)ᗮ` has derivative `-P'(v)`
(`TauCeti.hasFDerivAt_starProjection_orthogonal_span_singleton`).

Along a curve `γ` with `γ(s) ≠ 0`, the projection `Π(s) = (ℝ ∙ γ s).starProjection` has
derivative `P'(γ s) (γ' s)` (`HasDerivAt.starProjection_span_singleton`), which sends `γ s` to
the part of `γ' s` orthogonal to `γ s`
(`TauCeti.starProjectionSpanSingletonFDeriv_apply_apply_self`), and the projection `Π ξ` of a
moving vector has derivative `Π' ξ + Π ξ'` (`HasDerivAt.starProjection_span_singleton_apply`).
Such moving projections split a space of sections along a nowhere-vanishing section, as the
longitudinal projection along the velocity of a trajectory does.

## Main definitions

* `TauCeti.starProjectionSpanSingletonFDeriv v`: the derivative at `v` of
  `u ↦ (ℝ ∙ u).starProjection`.

## Main results

* `TauCeti.hasFDerivAt_starProjection_span_singleton`: the projection onto `ℝ ∙ u` is
  differentiable at every `v ≠ 0`, and smooth there
  (`TauCeti.contDiffAt_starProjection_span_singleton`, `ContDiff.starProjection_span_singleton`).
* `TauCeti.hasFDerivAt_starProjection_orthogonal_span_singleton`: so is the projection onto
  `(ℝ ∙ u)ᗮ`.
* `HasDerivAt.starProjection_span_singleton`, `HasDerivAt.starProjection_span_singleton_apply`:
  the derivative of the projection onto a moving line along a curve, and the product rule for the
  projection of a moving vector.
* `TauCeti.norm_starProjectionSpanSingletonFDeriv_apply`: `‖P'(v) w‖ = ‖a‖ / ‖v‖` for the part `a`
  of `w` orthogonal to `v`.
* `TauCeti.isBigO_deriv_starProjection_span_singleton`: along any filter, the projection of a
  differentiable section onto the lines `ℝ ∙ γ s` of a differentiable curve `γ`, with `γ ≠ 0` and
  `γ' = O(γ)`, has derivative `O(g)` when the section and its derivative are `O(g)`.

## Implementation notes

Over `ℝ` the conjugation `starRingEnd ℝ` is the identity by definition, so the sesquilinear
`innerSL ℝ` is also a bilinear map `E →L[ℝ] E →L[ℝ] ℝ`; the derivative is computed from that
reading through `HasFDerivAt.clm_comp`. Over `ℂ` the projection onto `ℂ ∙ v` is only real
differentiable in `v`, which is why the statements are over `ℝ`.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti

/-- **The derivative of the projection onto the line `ℝ ∙ v`** in the direction `w`:
`ξ ↦ ‖v‖⁻² (⟪v, ξ⟫ a + ⟪a, ξ⟫ v)`, where `a` is the part of `w` orthogonal to `v`. It is the
derivative of `u ↦ (ℝ ∙ u).starProjection` at every `v ≠ 0`
(`TauCeti.hasFDerivAt_starProjection_span_singleton`), and it is zero at `v = 0`
(`TauCeti.starProjectionSpanSingletonFDeriv_zero`). -/
def starProjectionSpanSingletonFDeriv (v : E) : E →L[ℝ] E →L[ℝ] E :=
  (‖v‖ ^ 2)⁻¹ • (((rankOne ℝ).flip v + rankOne ℝ v).comp (ℝ ∙ v)ᗮ.starProjection)

/-- The value of `TauCeti.starProjectionSpanSingletonFDeriv`: the derivative of the projection
onto `ℝ ∙ v` in the direction `w` is `‖v‖⁻² (a ⊗ v* + v ⊗ a*)` for the part `a` of `w`
orthogonal to `v`. -/
theorem starProjectionSpanSingletonFDeriv_apply (v w : E) :
    starProjectionSpanSingletonFDeriv v w = (‖v‖ ^ 2)⁻¹ •
      (rankOne ℝ ((ℝ ∙ v)ᗮ.starProjection w) v + rankOne ℝ v ((ℝ ∙ v)ᗮ.starProjection w)) :=
  (rfl)

/-- The derivative of the projection onto `ℝ ∙ v` evaluated on a vector `ξ`:
`‖v‖⁻² (⟪v, ξ⟫ a + ⟪a, ξ⟫ v)` for the part `a` of `w` orthogonal to `v`. -/
@[simp]
theorem starProjectionSpanSingletonFDeriv_apply_apply (v w ξ : E) :
    starProjectionSpanSingletonFDeriv v w ξ = (‖v‖ ^ 2)⁻¹ •
      (⟪v, ξ⟫ • (ℝ ∙ v)ᗮ.starProjection w + ⟪(ℝ ∙ v)ᗮ.starProjection w, ξ⟫ • v) :=
  (rfl)

/-- **The moving line turns in the orthogonal direction**: for `v ≠ 0`, the derivative of the
projection onto `ℝ ∙ v` in the direction `w` sends `v` to the part of `w` orthogonal to `v`. -/
theorem starProjectionSpanSingletonFDeriv_apply_apply_self {v : E} (hv : v ≠ 0) (w : E) :
    starProjectionSpanSingletonFDeriv v w v = (ℝ ∙ v)ᗮ.starProjection w := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp [smul_smul, hv']

/-- **Moving `v` along its own line does not move the line**: the derivative of the projection
onto `ℝ ∙ v` in the direction `v` vanishes. -/
@[simp]
theorem starProjectionSpanSingletonFDeriv_apply_self (v : E) :
    starProjectionSpanSingletonFDeriv v v = 0 := by
  simp [starProjectionSpanSingletonFDeriv_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self v)]

/-- `starProjectionSpanSingletonFDeriv` vanishes at `v = 0`. This is a junk value: unless `E` is
trivial, the projection `u ↦ (ℝ ∙ u).starProjection` is discontinuous, so not differentiable, at
`u = 0`. -/
@[simp]
theorem starProjectionSpanSingletonFDeriv_zero :
    starProjectionSpanSingletonFDeriv (0 : E) = 0 := by
  ext w ξ
  simp

/-- **The norm of the derivative of the projection onto a moving line**: the derivative in the
direction `w` has operator norm `‖a‖ / ‖v‖`, where `a` is the part of `w` orthogonal to `v`. -/
theorem norm_starProjectionSpanSingletonFDeriv_apply (v w : E) :
    ‖starProjectionSpanSingletonFDeriv v w‖ = ‖(ℝ ∙ v)ᗮ.starProjection w‖ / ‖v‖ := by
  rw [starProjectionSpanSingletonFDeriv_apply]
  exact norm_inv_norm_sq_smul_rankOne_add_rankOne
    (inner_starProjection_orthogonal_singleton_eq_zero (𝕜 := ℝ) v w)

/-- The derivative of the projection onto `ℝ ∙ v` in the direction `w` has norm at most
`‖w‖ / ‖v‖`. -/
theorem norm_starProjectionSpanSingletonFDeriv_apply_le (v w : E) :
    ‖starProjectionSpanSingletonFDeriv v w‖ ≤ ‖w‖ / ‖v‖ := by
  rw [norm_starProjectionSpanSingletonFDeriv_apply]
  gcongr
  exact (ℝ ∙ v)ᗮ.norm_starProjection_apply_le w

/-- The derivative of the projection onto `ℝ ∙ v` has operator norm at most `‖v‖⁻¹`. -/
theorem norm_starProjectionSpanSingletonFDeriv_le (v : E) :
    ‖starProjectionSpanSingletonFDeriv v‖ ≤ ‖v‖⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 (norm_nonneg v)) fun w ↦ by
    simpa [div_eq_inv_mul] using norm_starProjectionSpanSingletonFDeriv_apply_le v w

/-- The projection onto `ℝ ∙ u` as the operator `‖u‖⁻² ⟪u, ·⟫ u`, read through the real-bilinear
`innerSL ℝ`. -/
private theorem starProjection_span_singleton_eq_smul_comp :
    (fun u : E ↦ (ℝ ∙ u).starProjection) = fun u ↦ (‖u‖ ^ 2)⁻¹ •
      (ContinuousLinearMap.toSpanSingleton ℝ u).comp (innerSL ℝ u) := by
  funext u
  rw [Submodule.starProjection_span_singleton_eq_inv_norm_sq_smul_rankOne, rankOne_def']
  -- `innerSL ℝ u` read as a real-linear functional, see the implementation notes.
  rfl

/-- **The projection onto the line `ℝ ∙ u` is differentiable in `u ≠ 0`**, with derivative
`TauCeti.starProjectionSpanSingletonFDeriv`. -/
theorem hasFDerivAt_starProjection_span_singleton {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun u : E ↦ (ℝ ∙ u).starProjection) (starProjectionSpanSingletonFDeriv v) v := by
  have hF := starProjection_span_singleton_eq_smul_comp (E := E)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hinv : HasFDerivAt (fun u : E ↦ (‖u‖ ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((‖v‖ ^ 2) ^ 2)⁻¹)).comp
        (2 • innerSL ℝ v)) v :=
    (hasFDerivAt_inv hv2).comp v (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hspan : HasFDerivAt (fun u : E ↦ ContinuousLinearMap.toSpanSingleton ℝ u)
      (ContinuousLinearMap.toSpanSingletonCLE : E ≃L[ℝ] ℝ →L[ℝ] E).toContinuousLinearMap v :=
    (ContinuousLinearMap.toSpanSingletonCLE : E ≃L[ℝ] ℝ →L[ℝ] E).hasFDerivAt
  have hinner : HasFDerivAt (fun u : E ↦ innerSL ℝ u) (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  rw [hF]
  convert hinv.smul (hspan.clm_comp hinner) using 1
  ext w ξ
  -- `innerSL_apply_apply` for the real-bilinear reading of `innerSL ℝ`.
  have hinner_apply (a b : E) : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a b = ⟪a, b⟫ := rfl
  simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    inner_sub_left, real_inner_smul_left, hinner_apply]
  module

/-- **The projection onto the line `ℝ ∙ u` is smooth in `u ≠ 0`.** -/
theorem contDiffAt_starProjection_span_singleton {n : WithTop ℕ∞} {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ n (fun u : E ↦ (ℝ ∙ u).starProjection) v := by
  rw [starProjection_span_singleton_eq_smul_comp]
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv hv2).smul
    ((ContinuousLinearMap.toSpanSingletonCLE : E ≃L[ℝ] ℝ →L[ℝ] E).contDiff.contDiffAt.clm_comp
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.contDiffAt)

/-- **The projection onto the hyperplane `(ℝ ∙ u)ᗮ` is differentiable in `u ≠ 0`**, with
derivative the negative of that of the projection onto `ℝ ∙ u`. -/
theorem hasFDerivAt_starProjection_orthogonal_span_singleton {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun u : E ↦ (ℝ ∙ u)ᗮ.starProjection)
      (-starProjectionSpanSingletonFDeriv v) v := by
  rw [funext fun u : E ↦ Submodule.starProjection_orthogonal (ℝ ∙ u)]
  have h := (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) v).sub
    (hasFDerivAt_starProjection_span_singleton hv)
  rwa [zero_sub] at h

end TauCeti

/-- **The projection onto a moving line is smooth**: if `γ` is `Cⁿ` and never vanishes, then
`t ↦ (ℝ ∙ γ t).starProjection` is `Cⁿ`. -/
theorem ContDiff.starProjection_span_singleton {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {γ : F → E} (hγ : ContDiff ℝ n γ) (h0 : ∀ t, γ t ≠ 0) :
    ContDiff ℝ n fun t ↦ (ℝ ∙ γ t).starProjection :=
  contDiff_iff_contDiffAt.2 fun t ↦
    (TauCeti.contDiffAt_starProjection_span_singleton (h0 t)).comp t hγ.contDiffAt

/-- **The derivative of the projection onto a moving line, within a set**: if `γ` has derivative
`γ'` within `s` at `t` and `γ t ≠ 0`, then `r ↦ (ℝ ∙ γ r).starProjection` has derivative
`TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ'` within `s` at `t`. -/
theorem HasDerivWithinAt.starProjection_span_singleton {γ : ℝ → E} {γ' : E} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ γ' s t) (ht : γ t ≠ 0) :
    HasDerivWithinAt (fun r ↦ (ℝ ∙ γ r).starProjection)
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ') s t :=
  (TauCeti.hasFDerivAt_starProjection_span_singleton ht).comp_hasDerivWithinAt t hγ

/-- **The derivative of the projection onto a moving line**: if `γ` has derivative `γ'` at `t`
and `γ t ≠ 0`, then `r ↦ (ℝ ∙ γ r).starProjection` has derivative
`TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ'` at `t`. -/
theorem HasDerivAt.starProjection_span_singleton {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (ht : γ t ≠ 0) :
    HasDerivAt (fun r ↦ (ℝ ∙ γ r).starProjection)
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ') t :=
  (TauCeti.hasFDerivAt_starProjection_span_singleton ht).comp_hasDerivAt t hγ

/-- **The product rule for the projection of a moving vector onto a moving line, within a set**:
`∇ (Π ξ) = Π' ξ + Π ∇ξ` for `Π(r) = (ℝ ∙ γ r).starProjection`. -/
theorem HasDerivWithinAt.starProjection_span_singleton_apply {γ ξ : ℝ → E} {γ' ξ' : E}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ γ' s t) (ht : γ t ≠ 0)
    (hξ : HasDerivWithinAt ξ ξ' s t) :
    HasDerivWithinAt (fun r ↦ (ℝ ∙ γ r).starProjection (ξ r))
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ' (ξ t) +
        (ℝ ∙ γ t).starProjection ξ') s t :=
  HasDerivWithinAt.clm_apply (hγ.starProjection_span_singleton ht) hξ

/-- **The product rule for the projection of a moving vector onto a moving line**:
`∇ (Π ξ) = Π' ξ + Π ∇ξ` for `Π(r) = (ℝ ∙ γ r).starProjection`. -/
theorem HasDerivAt.starProjection_span_singleton_apply {γ ξ : ℝ → E} {γ' ξ' : E} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (ht : γ t ≠ 0) (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun r ↦ (ℝ ∙ γ r).starProjection (ξ r))
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ' (ξ t) +
        (ℝ ∙ γ t).starProjection ξ') t :=
  HasDerivAt.clm_apply (hγ.starProjection_span_singleton ht) hξ

namespace TauCeti

/-- **The rate of the derivative of a projected section.** Along a filter where `γ' = O(γ)` and
`γ ≠ 0`, the projection of a section `ξ` onto the lines `ℝ ∙ γ s` has derivative `O(g)` as soon as
`ξ` and `ξ'` are `O(g)`. -/
theorem isBigO_deriv_starProjection_span_singleton {l : Filter ℝ} {γ ξ : ℝ → E} {g : ℝ → ℝ}
    (hγ : ∀ᶠ s in l, DifferentiableAt ℝ γ s) (hne : ∀ᶠ s in l, γ s ≠ 0)
    (hγO : deriv γ =O[l] γ) (hξ : ∀ᶠ s in l, DifferentiableAt ℝ ξ s) (hξO : ξ =O[l] g)
    (hξO' : deriv ξ =O[l] g) :
    (deriv fun s ↦ (ℝ ∙ γ s).starProjection (ξ s)) =O[l] g := by
  -- `(Π ξ)' = Π' ξ + Π ξ'` with `Π' = O(1)`
  have hP'O : (fun s ↦ starProjectionSpanSingletonFDeriv (γ s) (deriv γ s)) =O[l]
      fun _ ↦ (1 : ℝ) := by
    obtain ⟨K, hK⟩ := hγO.bound
    refine IsBigO.of_bound K ((hK.and hne).mono fun s hs ↦ ?_)
    rw [norm_one, mul_one]
    exact (norm_starProjectionSpanSingletonFDeriv_apply_le _ _).trans
      ((div_le_iff₀ (norm_pos_iff.2 hs.2)).2 hs.1)
  refine ((by simpa using hP'O.clm_apply hξO :
    (fun s ↦ starProjectionSpanSingletonFDeriv (γ s) (deriv γ s) (ξ s)) =O[l] g).add
      ((isBigO_starProjection_apply (fun s ↦ ℝ ∙ γ s) _).trans hξO')).congr' ?_ .rfl
  filter_upwards [hγ, hne, hξ] with s h₁ h₂ h₃
  exact (h₁.hasDerivAt.starProjection_span_singleton_apply h₂ h₃.hasDerivAt).deriv.symm

end TauCeti
