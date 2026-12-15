/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Entropy pairs of systems of conservation laws

Consider a system of conservation laws `∂ₜu + Σⱼ ∂ⱼ fⱼ(u) = 0` with states in a real normed
space `E` and fluxes `fⱼ : E → E`. An entropy pair on a set `U` of states is an entropy
`η : E → ℝ` with entropy fluxes `qⱼ : E → ℝ` such that `Dqⱼ(u) = Dη(u) ∘ Dfⱼ(u)` at each
`u ∈ U`. In coordinates this is `∇qⱼ = Dfⱼᵀ ∇η`. Along a classical solution with values in `U`,
the chain rule then gives the additional conservation law `∂ₜη(u) + Σⱼ ∂ⱼ qⱼ(u) = 0`.

The Friedrichs-Lax theorem says that the existence of an entropy flux forces a symmetry: the
bilinear form `(v, w) ↦ D²η(u)(Dfⱼ(u) v, w)` is symmetric. For a strictly convex entropy, the
Hessian `D²η` is then a symmetrizer of the system.

## Main definitions

* `TauCeti.IsEntropyPair f U η q`: `η` and each `fⱼ` are differentiable at each `u ∈ U`, and
  `qⱼ` has the derivative `Dη(u) ∘ Dfⱼ(u)` there.

## Main statements

* `TauCeti.IsEntropyPair.isSymm_hessian_comp_fderiv`: if `U` is a neighbourhood of `u` and
  `Dfⱼ` is continuous at `u`, then
  `D²η(u)(Dfⱼ(u) v, w) = D²η(u)(Dfⱼ(u) w, v)` for all `v` and `w`. No convexity and no
  differentiability of `Dη` is assumed: where `Dη` is not differentiable, both sides are `0`.

## References

* K. O. Friedrichs, P. D. Lax, *Systems of conservation equations with a convex extension*,
  Proc. Nat. Acad. Sci. U.S.A. 68 (1971).
-/

public section

open Topology

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → E → E} {U : Set E} {η : E → ℝ} {q : ι → E → ℝ}

/-- An **entropy pair** `(η, q)` on `U` for the fluxes `f`: at each `u ∈ U`, the entropy `η` and
each flux `f j` are differentiable, and the entropy flux `q j` has the derivative
`Dη(u) ∘ Df_j(u)`. This is the coordinate-free form of `∇q_j = Df_jᵀ ∇η`. -/
def IsEntropyPair (f : ι → E → E) (U : Set E) (η : E → ℝ) (q : ι → E → ℝ) : Prop :=
  ∀ u ∈ U, DifferentiableAt ℝ η u ∧ ∀ j, DifferentiableAt ℝ (f j) u ∧
    HasFDerivAt (q j) ((fderiv ℝ η u).comp (fderiv ℝ (f j) u)) u

/-- The defining condition of an entropy pair. -/
theorem isEntropyPair_iff : IsEntropyPair f U η q ↔ ∀ u ∈ U, DifferentiableAt ℝ η u ∧
    ∀ j, DifferentiableAt ℝ (f j) u ∧
      HasFDerivAt (q j) ((fderiv ℝ η u).comp (fderiv ℝ (f j) u)) u :=
  Iff.rfl

namespace IsEntropyPair

/-- The entropy of an entropy pair on `U` is differentiable at each point of `U`. -/
theorem differentiableAt (h : IsEntropyPair f U η q) {u : E} (hu : u ∈ U) :
    DifferentiableAt ℝ η u :=
  (h u hu).1

/-- Each flux of an entropy pair on `U` is differentiable at each point of `U`. -/
theorem differentiableAt_flux (h : IsEntropyPair f U η q) {u : E} (hu : u ∈ U) (j : ι) :
    DifferentiableAt ℝ (f j) u :=
  ((h u hu).2 j).1

/-- The entropy flux `q j` of an entropy pair on `U` has the derivative `Dη(u) ∘ Df_j(u)` at
each `u ∈ U`. -/
theorem hasFDerivAt (h : IsEntropyPair f U η q) {u : E} (hu : u ∈ U) (j : ι) :
    HasFDerivAt (q j) ((fderiv ℝ η u).comp (fderiv ℝ (f j) u)) u :=
  ((h u hu).2 j).2

/-- **Friedrichs-Lax symmetry.** Let `(η, q)` be an entropy pair on a neighbourhood `U` of `u`
for the fluxes `f`, and let `Df_j` be continuous at `u`. Then the bilinear form
`(v, w) ↦ D²η(u)(Df_j(u) v, w)` is symmetric. -/
theorem isSymm_hessian_comp_fderiv (h : IsEntropyPair f U η q) {u : E} (hU : U ∈ 𝓝 u)
    {j : ι} (hf : ContinuousAt (fderiv ℝ (f j)) u) (v w : E) :
    fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u v) w =
      fderiv ℝ (fderiv ℝ η) u (fderiv ℝ (f j) u w) v := by
  by_cases hη : DifferentiableAt ℝ (fderiv ℝ η) u
  swap
  · simp only [fderiv_zero_of_not_differentiableAt hη, zero_apply]
  have hsymm_η := second_derivative_symmetric_of_eventually
    (Filter.mem_of_superset hU fun y hy => (h.differentiableAt hy).hasFDerivAt) hη.hasFDerivAt
  -- Near `u`, the function `q j - Dη(u) ∘ f j` has the derivative `(Dη(y) - Dη(u)) ∘ Df_j(y)`.
  have hψ : ∀ᶠ y in 𝓝 u, HasFDerivAt (fun y => q j y - fderiv ℝ η u (f j y))
      ((fderiv ℝ η y - fderiv ℝ η u).comp (fderiv ℝ (f j) y)) y :=
    Filter.mem_of_superset hU fun y hy => ((h.hasFDerivAt hy j).sub
      ((fderiv ℝ η u).hasFDerivAt.comp y (h.differentiableAt_flux hy j).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.sub_comp _ _ _).symm
  -- The term `(Dη(y) - Dη(u)) ∘ (Df_j(y) - Df_j(u))` is `o(y - u)`.
  have hrem : HasFDerivAt (fun y => (fderiv ℝ η y - fderiv ℝ η u).comp
      (fderiv ℝ (f j) y - fderiv ℝ (f j) u)) (0 : E →L[ℝ] E →L[ℝ] ℝ) u := by
    refine HasFDerivAt.of_isLittleO ?_
    simp only [sub_self, ContinuousLinearMap.comp_zero, zero_apply, sub_zero]
    refine (Asymptotics.isBigO_of_le (l := 𝓝 u) fun y =>
      (ContinuousLinearMap.opNorm_comp_le (h := _) _).trans (Real.le_norm_self _)).trans_isLittleO
      ?_
    have := hη.hasFDerivAt.isBigO_sub.norm_norm.mul_isLittleO
      ((Asymptotics.isLittleO_one_iff (F := ℝ)).2 (tendsto_sub_nhds_zero_iff.2 hf)).norm_left
    simpa only [norm_one, mul_one, Asymptotics.isLittleO_norm_right] using this
  have hD := ((hη.hasFDerivAt.sub_const (fderiv ℝ η u)).clm_comp
    (hasFDerivAt_const (fderiv ℝ (f j) u) u)).add hrem
  have hq := second_derivative_symmetric_of_eventually hψ
    (hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      rw [Pi.add_apply, ← ContinuousLinearMap.comp_add, add_sub_cancel])) w v
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, zero_add, add_zero] at hq
  exact (hsymm_η _ _).trans (hq.trans (hsymm_η _ _))

end IsEntropyPair

/-- Burgers' equation `∂ₜu + ∂ₓ(u²/2) = 0` has the entropy pair `(u²/2, u³/3)`. -/
example : IsEntropyPair (fun (_ : Fin 1) (u : ℝ) => u ^ 2 / 2) Set.univ (fun u => u ^ 2 / 2)
    (fun _ u => u ^ 3 / 3) := by
  have hsq (u : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u :=
    ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by norm_num)
  refine isEntropyPair_iff.2 fun u _ =>
    ⟨(hsq u).differentiableAt, fun _ => ⟨(hsq u).differentiableAt, ?_⟩⟩
  rw [hasFDerivAt_iff_hasDerivAt, (hsq u).hasFDerivAt.fderiv]
  exact ((hasDerivAt_pow 3 u).div_const 3).congr_deriv (by norm_num [sq])

end TauCeti
