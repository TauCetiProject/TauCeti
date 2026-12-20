/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Bregman
public import TauCeti.Analysis.PDE.ConservationLaws.EntropyPair
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Relative entropy of systems of conservation laws

Let `(η, q)` be an entropy pair of the flux `f = (fⱼ)ⱼ` of the system `∂ₜu + Σⱼ ∂ⱼfⱼ(u) = 0`
(`TauCeti.IsEntropyPair`). The *relative entropy* of a state `a` with respect to a state `b` is
the Bregman divergence of `η`,
`η(a | b) = η(a) - η(b) - Dη(b)(a - b)` (`TauCeti.bregmanDiv η a b`), and the *relative entropy
fluxes* are `qⱼ(a | b) = qⱼ(a) - qⱼ(b) - Dη(b)(fⱼ(a) - fⱼ(b))`
(`TauCeti.relativeEntropyFlux (f j) η (q j) a b`). For a strongly convex entropy `η(a | b)`
measures the distance from `a` to `b`, and Dafermos and DiPerna's relative entropy method compares
an entropy solution `u` with a classical solution `ū` through the evolution of `η(u | ū)`: the
quantity `∂ₜη(u | ū) + Σⱼ ∂ⱼqⱼ(u | ū)` contains no first-order terms in `u - ū`, only
`-Σⱼ D²η(ū)(∂ⱼū, fⱼ(u | ū))`, where `fⱼ(a | b) = fⱼ(a) - fⱼ(b) - Dfⱼ(b)(a - b)` is quadratic in
`a - b`. This file proves the identity for two classical solutions, together with the quadratic
bounds on compact convex sets of states that make it useful: the relative fluxes `qⱼ(u | ū)` and
`fⱼ(u | ū)` are at most constant multiples of `η(u | ū)`. The first bound gives the finite speed
`s` of the cones on which the relative entropy is controlled, the second the Grönwall constant.

## Main definitions

* `TauCeti.relativeEntropyFlux f η q a b`: the relative entropy flux
  `q(a | b) = q(a) - q(b) - Dη(b)(f(a) - f(b))`. For the identity flux and `q = η` it is the
  relative entropy `TauCeti.bregmanDiv η a b` (`TauCeti.relativeEntropyFlux_id`).

## Main results

* `HasFDerivAt.relativeEntropyFlux`: the derivative of `x ↦ q(u(x) | ū(x))` along two
  differentiable maps.
* `TauCeti.IsEntropyPair.hessian_apply_fderiv_apply`: the flux Jacobian `Dfⱼ(b)` is self-adjoint
  for the Hessian, `D²η(b)(v, Dfⱼ(b) w) = D²η(b)(Dfⱼ(b) v, w)`.
* `TauCeti.IsEntropyPair.fderiv_bregmanDiv_add_sum_fderiv_relativeEntropyFlux`: **the relative
  entropy identity**, `∂_τ η(u | ū) + Σⱼ ∂_{ξⱼ} qⱼ(u | ū) = -Σⱼ D²η(ū)(∂_{ξⱼ}ū, fⱼ(u | ū))` at a
  point where two maps `u`, `ū` solve the system.
* `TauCeti.IsEntropyPair.abs_relativeEntropyFlux_le`: `|qⱼ(a | b)| ≤ L M ‖a - b‖²` on a convex
  set on which `Dη` is `L`-Lipschitz and `‖Dfⱼ‖ ≤ M`;
  `TauCeti.IsEntropyPair.exists_abs_relativeEntropyFlux_le` gives such a constant on a compact
  convex set for `C²` data.
* `TauCeti.IsEntropyPair.exists_abs_relativeEntropyFlux_le_mul_bregmanDiv`: for an entropy that
  is `α`-strongly convex on a compact convex set `K`, `|qⱼ(a | b)| ≤ s η(a | b)` on `K`, the
  finiteness of the speed `s`; `TauCeti.exists_norm_sub_sub_fderiv_le_mul_bregmanDiv` is the bound
  `‖fⱼ(a | b)‖ ≤ c η(a | b)`.

## References

* C. M. Dafermos, *The second law of thermodynamics and stability*, Arch. Rational Mech. Anal. 70
  (1979), 167–179.
* R. J. DiPerna, *Uniqueness of solutions to hyperbolic conservation laws*, Indiana Univ. Math. J.
  28 (1979), 137–188.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016,
  Section 5.3.
-/

public section

open Set Filter Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace TauCeti

/-- The **relative entropy flux** `q(a | b) = q(a) - q(b) - Dη(b)(f(a) - f(b))` of the entropy
flux `q` of `η` for the flux `f`, at the state `a` relative to the state `b`. With the identity
flux and `q = η` it is the relative entropy `η(a | b)`, the Bregman divergence
`TauCeti.bregmanDiv η a b`. -/
noncomputable def relativeEntropyFlux (f : E → E) (η q : E → ℝ) (a b : E) : ℝ :=
  q a - q b - fderiv ℝ η b (f a - f b)

theorem relativeEntropyFlux_def (f : E → E) (η q : E → ℝ) (a b : E) :
    relativeEntropyFlux f η q a b = q a - q b - fderiv ℝ η b (f a - f b) :=
  (rfl)

@[simp]
theorem relativeEntropyFlux_self (f : E → E) (η q : E → ℝ) (a : E) :
    relativeEntropyFlux f η q a a = 0 := by
  simp [relativeEntropyFlux_def]

/-- The relative entropy flux of the identity flux with `q = η` is the relative entropy, the
Bregman divergence of `η`. -/
@[simp]
theorem relativeEntropyFlux_id (η : E → ℝ) (a b : E) :
    relativeEntropyFlux id η η a b = bregmanDiv η a b := by
  simp only [relativeEntropyFlux_def, bregmanDiv_def, id_eq]

end TauCeti

open TauCeti

/-- **The derivative of a relative entropy flux along two maps.** If `u` and `ū` have derivatives
`u'` and `ū'` at `p`, `Dη` is differentiable at `ū(p)`, and `f` and `q` are differentiable at
`u(p)` and `ū(p)`, then `x ↦ q(u(x) | ū(x))` has derivative
`Dq(u) u' - Dq(ū) ū' - D²η(ū)(ū' ·, f(u) - f(ū)) - Dη(ū)(Df(u) u' - Df(ū) ū')` at `p`. -/
theorem HasFDerivAt.relativeEntropyFlux {f : E → E} {η q : E → ℝ} {u ū : F → E}
    {u' ū' : F →L[ℝ] E} {p : F} (hu : HasFDerivAt u u' p) (hū : HasFDerivAt ū ū' p)
    (hη : DifferentiableAt ℝ (fderiv ℝ η) (ū p)) (hf : DifferentiableAt ℝ f (u p))
    (hf' : DifferentiableAt ℝ f (ū p)) (hq : DifferentiableAt ℝ q (u p))
    (hq' : DifferentiableAt ℝ q (ū p)) :
    HasFDerivAt (fun x ↦ relativeEntropyFlux f η q (u x) (ū x))
      ((fderiv ℝ q (u p)).comp u' - (fderiv ℝ q (ū p)).comp ū' -
        ((fderiv ℝ (fderiv ℝ η) (ū p)).comp ū').flip (f (u p) - f (ū p)) -
        (fderiv ℝ η (ū p)).comp ((fderiv ℝ f (u p)).comp u' - (fderiv ℝ f (ū p)).comp ū')) p := by
  have hDη := (hη.hasFDerivAt.comp p hū).clm_apply
    ((hf.hasFDerivAt.comp p hu).sub (hf'.hasFDerivAt.comp p hū))
  have h := ((hq.hasFDerivAt.comp p hu).sub (hq'.hasFDerivAt.comp p hū)).sub hDη
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

namespace TauCeti

namespace IsEntropyPair

variable {ι : Type*} {f : ι → E → E} {U K : Set E} {η : E → ℝ} {q : ι → E → ℝ}

/-- **The flux Jacobian is self-adjoint for the Hessian of the entropy.** If `(η, q)` is an
entropy pair of `f` on a neighbourhood of `b` and `Dfⱼ` is continuous at `b`, then
`D²η(b)(v, Dfⱼ(b) w) = D²η(b)(Dfⱼ(b) v, w)`. This is the Friedrichs–Lax symmetry
`TauCeti.IsEntropyPair.isSymm_hessian_comp_fderiv` combined with the symmetry of `D²η(b)`. -/
theorem hessian_apply_fderiv_apply (h : IsEntropyPair f U η q) {b : E} (hU : U ∈ 𝓝 b) {j : ι}
    (hf : ContinuousAt (fderiv ℝ (f j)) b) (v w : E) :
    fderiv ℝ (fderiv ℝ η) b v (fderiv ℝ (f j) b w) =
      fderiv ℝ (fderiv ℝ η) b (fderiv ℝ (f j) b v) w := by
  by_cases hη : DifferentiableAt ℝ (fderiv ℝ η) b
  swap
  · simp [fderiv_zero_of_not_differentiableAt hη]
  have hsymm := second_derivative_symmetric_of_eventually
    (Filter.mem_of_superset hU fun y hy ↦ (h.differentiableAt hy).hasFDerivAt) hη.hasFDerivAt
  rw [hsymm, h.isSymm_hessian_comp_fderiv hU hf]

/-- **The relative entropy identity.** Let `(η, q)` be an entropy pair of `f`, and let
`u, ū : F → E` be differentiable at `p`, with `u(p) ∈ U`, `U` a neighbourhood of `ū(p)`, `Dη`
differentiable and every `Dfⱼ` continuous at `ū(p)`. If both maps solve
`∂_τ u + Σⱼ ∂_{ξⱼ} fⱼ(u) = 0` at `p`, for a time direction `τ` and space directions `ξⱼ`, then the
relative entropy `η(u | ū)` and the relative entropy fluxes `qⱼ(u | ū)` satisfy
`∂_τ η(u | ū) + Σⱼ ∂_{ξⱼ} qⱼ(u | ū) = -Σⱼ D²η(ū)(∂_{ξⱼ} ū, fⱼ(u) - fⱼ(ū) - Dfⱼ(ū)(u - ū))`
at `p`. The right side is quadratic in `u - ū`. -/
theorem fderiv_bregmanDiv_add_sum_fderiv_relativeEntropyFlux [Fintype ι]
    (h : IsEntropyPair f U η q) {u ū : F → E} {p : F} (hu : DifferentiableAt ℝ u p)
    (hū : DifferentiableAt ℝ ū p) (hup : u p ∈ U) (hU : U ∈ 𝓝 (ū p))
    (hη : DifferentiableAt ℝ (fderiv ℝ η) (ū p))
    (hf : ∀ j, ContinuousAt (fderiv ℝ (f j)) (ū p)) (τ : F) (ξ : ι → F)
    (hsol : fderiv ℝ u p τ + ∑ j, fderiv ℝ (f j ∘ u) p (ξ j) = 0)
    (hsol' : fderiv ℝ ū p τ + ∑ j, fderiv ℝ (f j ∘ ū) p (ξ j) = 0) :
    fderiv ℝ (fun x ↦ bregmanDiv η (u x) (ū x)) p τ +
        ∑ j, fderiv ℝ (fun x ↦ relativeEntropyFlux (f j) η (q j) (u x) (ū x)) p (ξ j) =
      -∑ j, fderiv ℝ (fderiv ℝ η) (ū p) (fderiv ℝ ū p (ξ j))
        (f j (u p) - f j (ū p) - fderiv ℝ (f j) (ū p) (u p - ū p)) := by
  have hūp : ū p ∈ U := mem_of_mem_nhds hU
  have hB := hu.hasFDerivAt.relativeEntropyFlux (f := id) hū.hasFDerivAt hη differentiableAt_id
    differentiableAt_id (h.differentiableAt hup) (h.differentiableAt hūp)
  simp only [relativeEntropyFlux_id] at hB
  have hQ (j : ι) := hu.hasFDerivAt.relativeEntropyFlux hū.hasFDerivAt hη
    (h.differentiableAt_flux hup j) (h.differentiableAt_flux hūp j)
    (h.differentiableAt_entropyFlux hup j) (h.differentiableAt_entropyFlux hūp j)
  rw [hB.fderiv]
  simp only [(hQ _).fderiv, h.fderiv_entropyFlux hup, h.fderiv_entropyFlux hūp,
    fderiv_comp p (h.differentiableAt_flux hup _) hu,
    fderiv_comp p (h.differentiableAt_flux hūp _) hū, fderiv_id, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, id] at hsol hsol' ⊢
  -- Test the equation of `u` against `Dη(u)` and `Dη(ū)`, and that of `ū` against
  -- `D²η(ū)(·, u - ū)`, moving `Dfⱼ(ū)` across `D²η(ū)` by the Friedrichs–Lax symmetry.
  have h₁ := congrArg (fderiv ℝ η (u p)) hsol
  have h₂ := congrArg (fderiv ℝ η (ū p)) hsol
  have h₃ := congrArg (fun v ↦ fderiv ℝ (fderiv ℝ η) (ū p) v (u p - ū p)) hsol'
  simp only [map_add, map_sum, map_zero, add_apply, FunLike.coe_sum, Finset.sum_apply,
    zero_apply, ← h.hessian_apply_fderiv_apply hU (hf _)] at h₁ h₂ h₃
  simp only [ContinuousLinearMap.id_apply, map_sub, Finset.sum_sub_distrib] at h₃ ⊢
  linear_combination h₁ - h₂ - h₃

/-- **The relative entropy flux is quadratic.** Let `(η, q)` be an entropy pair of `f` on `U`, and
let `K ⊆ U` be convex, with `Dη` `L`-Lipschitz on `K` and `‖Dfⱼ‖ ≤ M` on `K`. Then
`|qⱼ(a | b)| ≤ L M ‖a - b‖²` for `a, b ∈ K`. -/
theorem abs_relativeEntropyFlux_le (h : IsEntropyPair f U η q) (hKU : K ⊆ U) (hK : Convex ℝ K)
    {L : ℝ≥0} (hL : LipschitzOnWith L (fderiv ℝ η) K) {j : ι} {M : ℝ}
    (hM : ∀ x ∈ K, ‖fderiv ℝ (f j) x‖ ≤ M) {a b : E} (ha : a ∈ K) (hb : b ∈ K) :
    |relativeEntropyFlux (f j) η (q j) a b| ≤ L * M * ‖a - b‖ ^ 2 := by
  -- `x ↦ qⱼ(x) - Dη(b)(fⱼ(x))` has derivative `(Dη(x) - Dη(b)) ∘ Dfⱼ(x)`, of norm at most
  -- `L ‖x - b‖ M ≤ L M ‖a - b‖` on the segment from `b` to `a`.
  have hseg : segment ℝ b a ⊆ K := hK.segment_subset hb ha
  have hderiv (x : E) (hx : x ∈ segment ℝ b a) :
      HasFDerivWithinAt (fun y ↦ q j y - fderiv ℝ η b (f j y))
        ((fderiv ℝ η x - fderiv ℝ η b).comp (fderiv ℝ (f j) x)) (segment ℝ b a) x := by
    have hx' := hKU (hseg hx)
    refine (((h.hasFDerivAt hx' j).sub ((fderiv ℝ η b).hasFDerivAt.comp x
      (h.differentiableAt_flux hx' j).hasFDerivAt)).congr_fderiv ?_).hasFDerivWithinAt
    rw [ContinuousLinearMap.sub_comp]
  have hbound (x : E) (hx : x ∈ segment ℝ b a) :
      ‖(fderiv ℝ η x - fderiv ℝ η b).comp (fderiv ℝ (f j) x)‖ ≤ L * M * ‖a - b‖ := by
    have hxb : ‖x - b‖ ≤ ‖a - b‖ := by
      simpa [dist_eq_norm, norm_sub_rev a b] using segment_subset_closedBall_left b a hx
    have hLx : ‖fderiv ℝ η x - fderiv ℝ η b‖ ≤ L * ‖a - b‖ := by
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul x (hseg hx) b hb).trans (by rw [dist_eq_norm]; gcongr)
    calc ‖(fderiv ℝ η x - fderiv ℝ η b).comp (fderiv ℝ (f j) x)‖
        ≤ ‖fderiv ℝ η x - fderiv ℝ η b‖ * ‖fderiv ℝ (f j) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L * ‖a - b‖ * M :=
        mul_le_mul hLx (hM x (hseg hx)) (norm_nonneg _) (by positivity)
      _ = L * M * ‖a - b‖ := by ring
  have h := (convex_segment b a).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
  rw [← Real.norm_eq_abs, relativeEntropyFlux_def, sq, ← mul_assoc]
  convert h using 2
  rw [map_sub]
  ring

/-- **The relative entropy flux is quadratic on compact convex sets.** Let `(η, q)` be an entropy
pair of `f` on an open set `U`, with `η` of class `C²` and `fⱼ` of class `C¹` on `U`. On a compact
convex `K ⊆ U` there is a constant `C` with `|qⱼ(a | b)| ≤ C ‖a - b‖²` for all `a, b ∈ K`. -/
theorem exists_abs_relativeEntropyFlux_le (h : IsEntropyPair f U η q) (hU : IsOpen U)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U) (hη : ContDiffOn ℝ 2 η U) {j : ι}
    (hf : ContDiffOn ℝ 1 (f j) U) :
    ∃ C, ∀ a ∈ K, ∀ b ∈ K, |relativeEntropyFlux (f j) η (q j) a b| ≤ C * ‖a - b‖ ^ 2 := by
  obtain ⟨L, hL⟩ := ((hη.fderiv_of_isOpen hU (by norm_num)).mono hKU).exists_lipschitzOnWith
    one_ne_zero hKc hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  exact ⟨L * M, fun a ha b hb ↦ h.abs_relativeEntropyFlux_le hKU hKc hL hM ha hb⟩

/-- **The relative entropy controls the relative entropy flux.** Let `(η, q)` be an entropy pair
of `f` on an open set `U`, with `η` of class `C²` and `fⱼ` of class `C¹` on `U`, and let `η` be
`α`-strongly convex, `α > 0`, on a compact convex `K ⊆ U`. Then there is `s` with
`|qⱼ(a | b)| ≤ s η(a | b)` for all `a, b ∈ K`: the speed `sup |qⱼ(a | b)| / η(a | b)` over
`a ≠ b` in `K`, with which the relative entropy method shrinks its cones, is finite. -/
theorem exists_abs_relativeEntropyFlux_le_mul_bregmanDiv (h : IsEntropyPair f U η q)
    (hU : IsOpen U) (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U) (hη : ContDiffOn ℝ 2 η U)
    {j : ι} (hf : ContDiffOn ℝ 1 (f j) U) {α : ℝ} (hα : 0 < α) (hconv : StrongConvexOn K α η) :
    ∃ s, ∀ a ∈ K, ∀ b ∈ K, |relativeEntropyFlux (f j) η (q j) a b| ≤ s * bregmanDiv η a b := by
  obtain ⟨C, hC⟩ := h.exists_abs_relativeEntropyFlux_le hU hK hKc hKU hη hf
  refine ⟨2 * max C 0 / α, fun a ha b hb ↦ ?_⟩
  have hB := hconv.mul_norm_sub_sq_le_bregmanDiv ha hb (h.differentiableAt (hKU hb))
  calc |relativeEntropyFlux (f j) η (q j) a b| ≤ max C 0 * ‖a - b‖ ^ 2 :=
        (hC a ha b hb).trans (by gcongr; exact le_max_left _ _)
    _ = 2 * max C 0 / α * (α / 2 * ‖a - b‖ ^ 2) := by field_simp
    _ ≤ 2 * max C 0 / α * bregmanDiv η a b := by gcongr

end IsEntropyPair

/-- **The relative entropy controls the relative flux.** Let `f` be of class `C²` and `η`
differentiable on an open set `U`, and let `η` be `α`-strongly convex, `α > 0`, on a compact
convex `K ⊆ U`. Then there is `c` with `‖f(a) - f(b) - Df(b)(a - b)‖ ≤ c η(a | b)` for all
`a, b ∈ K`. -/
theorem exists_norm_sub_sub_fderiv_le_mul_bregmanDiv {f : E → E} {η : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (hη : ∀ b ∈ K, DifferentiableAt ℝ η b) {α : ℝ} (hα : 0 < α) (hconv : StrongConvexOn K α η) :
    ∃ c, ∀ a ∈ K, ∀ b ∈ K, ‖f a - f b - fderiv ℝ f b (a - b)‖ ≤ c * bregmanDiv η a b := by
  obtain ⟨L, hL⟩ := ((hf.fderiv_of_isOpen hU (by norm_num)).mono hKU).exists_lipschitzOnWith
    one_ne_zero hKc hK
  refine ⟨2 * L / α, fun a ha b hb ↦ ?_⟩
  have hB := hconv.mul_norm_sub_sq_le_bregmanDiv ha hb (hη b hb)
  calc ‖f a - f b - fderiv ℝ f b (a - b)‖ ≤ L * ‖a - b‖ ^ 2 :=
        hL.norm_sub_sub_fderiv_le (fun x hx ↦ (hf.differentiableOn (by norm_num) x
          (hKU hx)).differentiableAt (hU.mem_nhds (hKU hx))) hKc hb ha
    _ = 2 * L / α * (α / 2 * ‖a - b‖ ^ 2) := by field_simp
    _ ≤ 2 * L / α * bregmanDiv η a b := by gcongr

/-- For Burgers' equation `∂ₜu + ∂ₓ(u²/2) = 0` with the entropy pair `(u²/2, u³/3)`, the relative
entropy flux is `q(a | b) = (a - b)² (2a + b) / 6`. -/
example (a b : ℝ) :
    relativeEntropyFlux (fun u : ℝ ↦ u ^ 2 / 2) (fun u ↦ u ^ 2 / 2) (fun u ↦ u ^ 3 / 3) a b =
      (a - b) ^ 2 * (2 * a + b) / 6 := by
  have hη : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) b b :=
    ((hasDerivAt_pow 2 b).div_const 2).congr_deriv (by norm_num)
  rw [relativeEntropyFlux_def, hη.hasFDerivAt.fderiv]
  simp
  ring

end TauCeti
