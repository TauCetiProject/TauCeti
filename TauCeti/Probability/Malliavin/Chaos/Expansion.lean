/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.MultipleIntegral
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Probability.Malliavin.Decomposition

/-!
# The chaos expansion in multiple Wiener–Itô integrals

Let `W` be an isonormal Gaussian process indexed by `L²(T, μ)`, with multiple Wiener–Itô integrals
`I_q`. Every square-integrable functional `F` of `W` has an expansion

`F = ∑_q I_q(f_q)`

in `L²(P)`, with symmetric kernels `f_q ∈ L²(μ^q)`, and the kernels are determined by `F`. In any
such expansion `I_q(f_q)` is the chaos component `J_q F`, and `‖F‖² = ∑_q q! ‖f_q‖²`.

## Main results

* `TauCeti.IsMultipleWienerIntegral.existsUnique_hasSum`: the chaos expansion, with unique
  symmetric kernels.
* `TauCeti.IsMultipleWienerIntegral.chaosProj_eq_apply_of_hasSum`: if `F = ∑_q I_q(f_q)`, then
  `J_q F = I_q(f_q)`, for arbitrary kernels `f_q`.
* `TauCeti.IsMultipleWienerIntegral.hasSum_factorial_mul_norm_sq`: if `F = ∑_q I_q(f_q)` with
  symmetric kernels, then `‖F‖² = ∑_q q! ‖f_q‖²`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, Theorem 1.1.2,
  p. 13.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Corollary 2.7.8, p. 40.
-/

public section

open MeasureTheory
open scoped Nat

namespace TauCeti.IsMultipleWienerIntegral

variable {T Ω : Type*} [MeasurableSpace T] {mΩ : MeasurableSpace Ω} {μ : Measure T}
  {P : Measure Ω} {W : Lp ℝ 2 μ → Ω → ℝ}
  {I : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P} {F : Lp ℝ 2 P}

/-- If `F = ∑_q I_q(f_q)` in `L²(P)`, then `I_q(f_q)` is the component of `F` in the Wiener chaos of
order `q`. The kernels `f_q` need not be symmetric. -/
theorem chaosProj_eq_apply_of_hasSum (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    {f : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q)} (hF : HasSum (fun q ↦ I q (f q)) F) (q : ℕ) :
    chaosProj W P q F = I q (f q) := by
  rw [chaosProj_def]
  exact hW.orthogonalFamily_wienerChaos.starProjection_eq_of_hasSum
    (fun q ↦ hI.apply_mem_wienerChaos q (f q)) hF q

/-- **Parseval's identity for the kernels.** If `F = ∑_q I_q(f_q)` in `L²(P)` with symmetric
kernels `f_q`, then `‖F‖² = ∑_q q! ‖f_q‖²`. -/
theorem hasSum_factorial_mul_norm_sq (hW : IsIsonormal W P)
    (hI : IsMultipleWienerIntegral μ W P I) {f : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q)}
    (hf : ∀ q, f q ∈ symmetricKernels μ q) (hF : HasSum (fun q ↦ I q (f q)) F) :
    HasSum (fun q ↦ (q ! : ℝ) * ‖f q‖ ^ 2) (‖F‖ ^ 2) := by
  simpa only [hI.norm_apply_sq hW (hf _)] using
    hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
      (fun _ _ hpq ↦ hI.inner_apply_apply_of_ne hW hpq _ _) hF

/-- **The chaos expansion.** Every square-integrable functional `F` of an isonormal process indexed
by `L²(μ)` is the sum in `L²(P)` of multiple Wiener–Itô integrals `I_q(f_q)` for a unique family of
symmetric kernels `f_q ∈ L²(μ^q)`. -/
theorem existsUnique_hasSum (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    (hF : F ∈ gaussianL2 W P) :
    ∃! f : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q),
      (∀ q, f q ∈ symmetricKernels μ q) ∧ HasSum (fun q ↦ I q (f q)) F := by
  -- `J_q F` lies in the chaos of order `q`, the image of the symmetric kernels.
  have hex (q : ℕ) : ∃ f ∈ symmetricKernels μ q, I q f = chaosProj W P q F := by
    have h := chaosProj_apply_mem W P q F
    rwa [← hI.map_symmetricKernels hW q, Submodule.mem_map] at h
  choose f hf hIf using hex
  refine ⟨f, ⟨hf, by simpa only [hIf] using hW.hasSum_chaosProj hF⟩, fun g ⟨hg, hgF⟩ ↦ ?_⟩
  funext q
  refine hI.injOn_symmetricKernels hW q (hg q) (hf q) ?_
  rw [hIf, hI.chaosProj_eq_apply_of_hasSum hW hgF]

end TauCeti.IsMultipleWienerIntegral
