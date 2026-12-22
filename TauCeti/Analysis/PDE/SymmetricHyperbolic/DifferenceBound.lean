/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Holder.Jet.Bounds

/-!
# The difference of two solutions of a quasilinear symmetric hyperbolic system

Let `U₁` and `U₂` be classical solutions of `A⁰(U) ∂ₜU + Σᵢ Aⁱ(U) ∂ᵢU = F(U)`, and consider a
point where both take values in a compact set `K` of admissible states. Their difference
`W = U₁ - U₂` solves the linear system with the coefficients of `U₁` there, up to an error of
size `|W|`:

    |A⁰(U₁) ∂ₜW + Σᵢ Aⁱ(U₁) ∂ᵢW| ≤ C |W|,

where `C` depends only on the system, on `K` and on a bound for the first derivatives of `U₂`.
This holds because `A^μ` and `F` are Lipschitz on compact sets of states. It is the input of the
energy estimate for `W` which proves local uniqueness.

The proof compares the values at `U₁` and `U₂` of the *residual*
`A⁰(u) T(1, 0) + Σᵢ Aⁱ(u) T(0, eᵢ) - F(u)` of a state `u` and a spacetime derivative `T`, for the
same `T = ∂U₂`.

## Main declarations

* `TauCeti.QuasilinearSystem.exists_norm_principalPart_sub_le`: the difference bound.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
-/

public section

open Set Matrix Metric
open scoped ContDiff Matrix.Norms.Elementwise

namespace TauCeti.QuasilinearSystem

variable {n N : ℕ} (Q : QuasilinearSystem n N)

/-- On a compact set of admissible states, for spacetime derivatives bounded by `L`, the residual
`A⁰(u) T(1, 0) + Σᵢ Aⁱ(u) T(0, eᵢ) - F(u)` is Lipschitz in the state, uniformly in `T`. -/
theorem exists_lipschitzOnWith_principalPart_sub_source {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKQ : K ⊆ Q.domain) (L : ℝ) :
    ∃ C, ∀ T ∈ closedBall (0 : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) L,
      LipschitzOnWith C (fun u ↦ Q.principalPart u T - Q.source u) K := by
  have hsmooth := Q.contDiffOn_principalPart.sub
    (Q.contDiffOn_source.comp contDiffOn_fst fun _ h ↦ h.1)
  have hloc := (hsmooth.of_le (by simp)).locallyLipschitzOn_of_isOpen
    (Q.isOpen_domain.prod isOpen_univ)
  obtain ⟨C, hC⟩ := (hloc.mono (prod_mono hKQ (subset_univ _))).exists_lipschitzOnWith_of_compact
    (hK.prod (isCompact_closedBall 0 L))
  refine ⟨C, fun T hT ↦ ?_⟩
  have h := hC.comp (LipschitzWith.prodMk_right T).lipschitzOnWith fun u (hu : u ∈ K) ↦
    (⟨hu, hT⟩ : (u, T) ∈ K ×ˢ closedBall _ L)
  rwa [mul_one] at h

/-- **The difference bound.** For a compact set `K` of admissible states and `L`, there is a
constant `C` such that for all classical solutions `U₁`, `U₂` on a set `D`, at every point of `D`
where both take values in `K` and the derivative of `U₂` is bounded by `L`, the difference
`W = U₁ - U₂` satisfies `|A⁰(U₁) ∂ₜW + Σᵢ Aⁱ(U₁) ∂ᵢW| ≤ C |W|`. -/
theorem exists_norm_principalPart_sub_le {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKQ : K ⊆ Q.domain) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
      {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)},
      Q.IsClassicalSolution D U₁ → Q.IsClassicalSolution D U₂ →
        ∀ z ∈ D, U₁ z ∈ K → U₂ z ∈ K → ‖fderivWithin ℝ U₂ D z‖ ≤ L →
          ‖Q.principalPart (U₁ z) (fderivWithin ℝ (fun r ↦ U₁ r - U₂ r) D z)‖ ≤
            C * ‖U₁ z - U₂ z‖ := by
  obtain ⟨C, hC⟩ := Q.exists_lipschitzOnWith_principalPart_sub_source hK hKQ L
  refine ⟨C, C.coe_nonneg, fun {D U₁ U₂} h₁ h₂ z hz hK₁ hK₂ hL ↦ ?_⟩
  have hd := fderivWithin_fun_sub (h₁.uniqueDiffOn z hz)
    (h₁.contDiffOn_state.differentiableOn one_ne_zero z hz)
    (h₂.contDiffOn_state.differentiableOn one_ne_zero z hz)
  -- Both solutions satisfy the system, so only the change of the coefficients remains.
  have key : Q.principalPart (U₁ z) (fderivWithin ℝ (fun r ↦ U₁ r - U₂ r) D z) =
      (Q.principalPart (U₂ z) (fderivWithin ℝ U₂ D z) - Q.source (U₂ z)) -
        (Q.principalPart (U₁ z) (fderivWithin ℝ U₂ D z) - Q.source (U₁ z)) := by
    rw [hd, principalPart_sub, h₁.equation z hz, h₂.equation z hz]
    abel
  rw [key, norm_sub_rev (U₁ z)]
  exact (hC _ (mem_closedBall_zero_iff.2 hL)).norm_sub_le hK₂ hK₁

end TauCeti.QuasilinearSystem
