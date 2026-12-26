/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Iterated derivatives and monomials in compact-convergence closures

If a `C^k` function `ψ : ℝ → ℝ` has every affine rescaling `t ↦ ψ (a * t + θ)` in the
compact-convergence closure `M.closureOnCompacts` of a real submodule `M`, then taking difference
quotients with respect to `a` via `TauCeti.tendstoUniformlyOn_slope_of_tendstoUniformlyOn` shows
that `t ↦ t ^ k * iteratedDeriv k ψ (a * t + θ)`, and in particular
`t ↦ t ^ k * iteratedDeriv k ψ θ`, also lies in `M.closureOnCompacts`.

## Main results

* `TauCeti.pow_mul_iteratedDeriv_compAffine_mem_closureOnCompacts`: monomials weighted by
  iterated derivatives at `a * t + θ` lie in the compact-convergence closure.
* `TauCeti.pow_mul_iteratedDeriv_mem_closureOnCompacts`: monomials weighted by iterated
  derivatives at `θ` lie in the compact-convergence closure.

## References

* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8 (1999),
  143–195: proof of Proposition 3.4, p. 156.
* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken, *Multilayer feedforward networks with a
  nonpolynomial activation function can approximate any function*, Neural Networks 6 (1993),
  861–867.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- **Monomials from derivatives (affine form).** If `ψ` is `C^k` and every affine rescaling
`t ↦ ψ (a * t + θ)` lies in the compact-convergence closure `M.closureOnCompacts` of a submodule
`M`, then `t ↦ t ^ k * iteratedDeriv k ψ (a * t + θ)` also lies in `M.closureOnCompacts`. -/
theorem pow_mul_iteratedDeriv_compAffine_mem_closureOnCompacts {M : Submodule ℝ (ℝ → ℝ)}
    {ψ : ℝ → ℝ} {k : ℕ} (hψ : ContDiff ℝ k ψ)
    (hmem : ∀ a θ : ℝ, (fun t => ψ (a * t + θ)) ∈ M.closureOnCompacts) (a θ : ℝ) :
    (fun t => t ^ k * iteratedDeriv k ψ (a * t + θ)) ∈ M.closureOnCompacts := by
  induction k generalizing a θ with
  | zero => simpa using hmem a θ
  | succ k ih =>
    have hψ' := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hψ
    have hmem_slope : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        (fun t => slope (fun s => t ^ k * iteratedDeriv k ψ ((a + s) * t + θ)) 0 h) ∈
          closureOnCompacts (M : Set (ℝ → ℝ)) := by
      refine Eventually.of_forall fun h => Submodule.mem_closureOnCompacts.mp ?_
      have hfun : (fun t => slope (fun s => t ^ k * iteratedDeriv k ψ ((a + s) * t + θ)) 0 h) =
          h⁻¹ • ((fun t => t ^ k * iteratedDeriv k ψ ((a + h) * t + θ)) -
            (fun t => t ^ k * iteratedDeriv k ψ (a * t + θ))) := by
        ext t
        simp [slope_def_field, div_eq_inv_mul]
      rw [hfun]
      exact M.closureOnCompacts.smul_mem h⁻¹
        (M.closureOnCompacts.sub_mem (ih hψ'.1 (a + h) θ) (ih hψ'.1 a θ))
    refine Submodule.mem_closureOnCompacts.mpr
      (mem_closureOnCompacts_of_tendstoUniformlyOn hmem_slope fun K hK => ?_)
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcont : Continuous
        (fun p : ℝ × K => (p.2 : ℝ) ^ (k + 1) * deriv (iteratedDeriv k ψ) ((a + p.1) * p.2 + θ)) :=
      ((continuous_subtypeVal.comp continuous_snd).pow _).mul
        ((hψ'.2.continuous_deriv le_rfl).comp (by fun_prop))
    have hf' : TendstoUniformlyOn
        (fun s t => t ^ (k + 1) * deriv (iteratedDeriv k ψ) ((a + s) * t + θ))
        (fun t => t ^ (k + 1) * deriv (iteratedDeriv k ψ) ((a + 0) * t + θ)) (𝓝 0) K :=
      tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr (Continuous.tendstoUniformly _ hcont 0)
    have hslope := tendstoUniformlyOn_slope_of_tendstoUniformlyOn one_pos
      (f := fun s t => t ^ k * iteratedDeriv k ψ ((a + s) * t + θ))
      (f' := fun s t => t ^ (k + 1) * deriv (iteratedDeriv k ψ) ((a + s) * t + θ))
      (fun t _ s _ => by
        have hlin : HasDerivAt (fun u => (a + u) * t + θ) t s := by
          simpa using (((hasDerivAt_id s).const_add a).mul_const t).add_const θ
        have hcomp := (hψ'.2.differentiable_one.differentiableAt.hasDerivAt).comp s hlin
        exact (hcomp.const_mul (t ^ k)).congr_deriv (by ring))
      hf'
    simpa only [add_zero, iteratedDeriv_succ] using hslope

/-- **Monomials from derivatives.** If `ψ` is `C^k` and every affine rescaling `t ↦ ψ (a * t + θ)`
lies in `M.closureOnCompacts`, then `t ↦ t ^ k * iteratedDeriv k ψ θ` lies in
`M.closureOnCompacts` for every `θ`. -/
theorem pow_mul_iteratedDeriv_mem_closureOnCompacts {M : Submodule ℝ (ℝ → ℝ)} {ψ : ℝ → ℝ}
    {k : ℕ} (hψ : ContDiff ℝ k ψ)
    (hmem : ∀ a θ : ℝ, (fun t => ψ (a * t + θ)) ∈ M.closureOnCompacts) (θ : ℝ) :
    (fun t => t ^ k * iteratedDeriv k ψ θ) ∈ M.closureOnCompacts := by
  simpa using pow_mul_iteratedDeriv_compAffine_mem_closureOnCompacts hψ hmem 0 θ

end TauCeti
