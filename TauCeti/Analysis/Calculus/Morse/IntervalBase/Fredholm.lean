/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Fredholm
public import TauCeti.Analysis.Calculus.Morse.IntervalBase.Potential
import TauCeti.Analysis.Calculus.Morse.GradientFlow

/-!
# The scalar trajectory operators of the interval base

The negative gradient of the interval base potential is `a(t) = C t (1 - t²)`. A trajectory
from `0` to `1` forces `C > 0` and has a linearized operator `ξ ↦ ξ' - a'(γ) ξ` from
`W^{1,2}(ℝ, ℝ)` to `L²(ℝ, ℝ)`. It is surjective of Fredholm index one. The velocity spans its
kernel, and its formal adjoint is injective. At the constant endpoints, the operators are
`d/ds - C` and `d/ds + 2 C`, both bijective for `C ≠ 0`.

## Main declarations

* `TauCeti.index_trajectoryOperator_intervalBasePotential`,
  `TauCeti.exists_ker_trajectoryOperator_intervalBasePotential_eq_span`,
  `TauCeti.surjective_trajectoryOperator_intervalBasePotential` and
  `TauCeti.ker_trajectoryOperator_neg_intervalBasePotential_eq_bot`: the operator along a
  trajectory from `0` to `1`.
* `TauCeti.bijective_trajectoryOperator_intervalBasePotential_zero` and
  `TauCeti.bijective_trajectoryOperator_intervalBasePotential_one`: the operators at the constant
  trajectories.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps).
* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the linearized trajectory operator).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient Topology

namespace TauCeti

variable {C : ℝ}

open WeakDerivStep

variable {γ : ℝ → ℝ}
  {AL : Lp (ℝ →L[ℝ] ℝ) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}

/-- A trajectory from `0` to `1` forces the rate of the potential to be positive. -/
private theorem rate_pos_of_connecting_orbit
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1)) : 0 < C := by
  have hf := contDiff_intervalBasePotential C (n := 1)
  have h := hγ.mem_Icc_comp_neg_gradient (fun _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
    hf.continuous.continuousAt hf.continuous.continuousAt hbot htop 0
  have hC : 0 ≤ C := by
    have := h.1.trans h.2
    norm_num [intervalBasePotential_apply] at this
    linarith
  refine hC.lt_of_ne ?_
  rintro rfl
  have heq : ∀ t, γ t = γ 0 := fun t ↦ is_const_of_deriv_eq_zero
    (fun s ↦ (hγ s).differentiableAt) (fun s ↦ by simp [(hγ s).deriv]) t 0
  exact zero_ne_one ((tendsto_nhds_unique (hbot.congr heq) tendsto_const_nhds).trans
    (tendsto_nhds_unique tendsto_const_nhds (htop.congr heq)))

/-- Along a trajectory of the base flow from `0` to `1`, the linearized operator
`ξ ↦ ξ' - a'(γ) ξ`, with `a(t) = C t (1 - t²)`, is Fredholm. -/
theorem isFredholm_trajectoryOperator_intervalBasePotential
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) AL).IsFredholm := by
  have hC := (rate_pos_of_connecting_orbit hγ hbot htop).ne'
  exact hγ.isFredholm_trajectoryOperator_hessianOperator (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC)
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC) hbot htop hAL

/-- **The base operator has index one.** Along a trajectory of the base flow from
`0` to `1`, the linearized operator `ξ ↦ ξ' - a'(γ) ξ` has index `1`, the drop of the Morse index
from the maximum `0` to the minimum `1`. -/
theorem index_trajectoryOperator_intervalBasePotential
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) AL).index = 1 := by
  have hC := rate_pos_of_connecting_orbit hγ hbot htop
  rw [hγ.index_trajectoryOperator_hessianOperator (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC.ne')
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC.ne') hbot htop hAL,
    morseIndex_intervalBasePotential_zero hC, morseIndex_intervalBasePotential_one hC.le]
  simp

/-- **The kernel of the base operator is spanned by the velocity.** Along a trajectory `γ` of
the base flow from `0` to `1`, the kernel of `ξ ↦ ξ' - a'(γ) ξ` on `W^{1,2}(ℝ, ℝ)` is the line
through the element whose value is `γ'`. -/
theorem exists_ker_trajectoryOperator_intervalBasePotential_eq_span
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    ∃ u : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      ⇑(prev (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) u)
          =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] deriv γ ∧
        (trajectoryOperator (p := 2) AL).ker = ℝ ∙ u :=
  hγ.exists_ker_trajectoryOperator_hessianOperator_eq_span (Module.finrank_self ℝ)
    (contDiff_intervalBasePotential C) hbot htop zero_ne_one hAL

/-- **The base operator is onto.** Along a trajectory of the base flow from `0` to
`1`, the linearized operator `ξ ↦ ξ' - a'(γ) ξ` from `W^{1,2}(ℝ, ℝ)` to `L²(ℝ, ℝ)` is
surjective. -/
theorem surjective_trajectoryOperator_intervalBasePotential
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    Function.Surjective (trajectoryOperator (p := 2) AL) := by
  have hC := rate_pos_of_connecting_orbit hγ hbot htop
  exact (hγ.surjective_trajectoryOperator_hessianOperator_iff (Module.finrank_self ℝ)
    (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC.ne')
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC.ne') hbot htop zero_ne_one hAL).2
    (by rw [morseIndex_intervalBasePotential_zero hC, morseIndex_intervalBasePotential_one hC.le])

/-- **The adjoint of the base operator is injective.** Along a trajectory of the
base flow from `0` to `1`, the formal adjoint `-d/ds - a'(γ)` of the linearized operator has
trivial kernel on `W^{1,2}(ℝ, ℝ)`: the kernel of `ξ ↦ ξ' + a'(γ) ξ` vanishes. -/
theorem ker_trajectoryOperator_neg_intervalBasePotential_eq_bot
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) (-AL)).ker = ⊥ := by
  have hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      AL s = ContinuousLinearMap.adjoint (AL s) := by
    filter_upwards [hAL] with s hs
    rw [hs]
    exact (contDiff_intervalBasePotential C).contDiffAt.isSelfAdjoint_hessianOperator.isSymmetric
      |>.clm_adjoint_eq.symm
  exact (surjective_trajectoryOperator_iff_ker_neg_eq_bot hadj
    (isFredholm_trajectoryOperator_intervalBasePotential hγ hbot htop hAL).isClosed_range).1
    (surjective_trajectoryOperator_intervalBasePotential hγ hbot htop hAL)

/-- **The base operator at `0` is invertible.** For `C ≠ 0`, the linearized operator at
the constant trajectory at `0`, which is `ξ ↦ ξ' - C ξ`, is a bijection from `W^{1,2}(ℝ, ℝ)` onto
`L²(ℝ, ℝ)`. -/
theorem bijective_trajectoryOperator_intervalBasePotential_zero (hC : C ≠ 0)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun _ ↦ hessianOperator (intervalBasePotential C) 0) :
    Function.Bijective (trajectoryOperator (p := 2) AL) :=
  IsNondegenerateCriticalPoint.bijective_trajectoryOperator_hessianOperator
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC) hAL

/-- **The base operator at `1` is invertible.** For `C ≠ 0`, the linearized operator at
the constant trajectory at `1`, which is `ξ ↦ ξ' + 2 C ξ`, is a bijection from `W^{1,2}(ℝ, ℝ)`
onto `L²(ℝ, ℝ)`. -/
theorem bijective_trajectoryOperator_intervalBasePotential_one (hC : C ≠ 0)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun _ ↦ hessianOperator (intervalBasePotential C) 1) :
    Function.Bijective (trajectoryOperator (p := 2) AL) :=
  IsNondegenerateCriticalPoint.bijective_trajectoryOperator_hessianOperator
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC) hAL

end TauCeti

end
